import Doors.Tiles.WordPlan
import Doors.Problems

/-!
# From constraint logic to doors that are moved one by one

The reductions of Chapter 4. They are written with lists, so that their running time can be proved in
`Doors.Tiles.MotionPolyTime`. Here we prove that they are correct.
-/

namespace Doors.Tiles

open Relation Cslib.Complexity Cslib.Complexity.NCL

/-! ### The computed lists -/

/-- The numbers that describe a wire: the vertex and column where it starts, its column, and the vertex
and column where it ends; and its colour. -/
abbrev WireRec := (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × Bool

/-- All wires. -/
def wireRecs (g : AndOrGraph) (T : List ℕ) : List WireRec :=
  (List.range T.length).map fun e =>
    ((((midCol g T (g.portVertex e false), g.portVertex e false), T.idxOf e),
      (g.portVertex e true, midCol g T (g.portVertex e true))), blueEdge g e)

/-- The points of a wire with at most `B` points. -/
def recLine (B : ℕ) (r : WireRec) : List (ℕ × ℕ) :=
  ((List.range B).filter fun j => decide (j < lineLength r.1.1.1.1 r.1.1.1.2 r.1.1.2 r.1.2.1 r.1.2.2)).map
    fun j => linePoint r.1.1.1.1 r.1.1.1.2 r.1.1.2 r.1.2.1 r.1.2.2 j

/-- The segments, the tiles in which some door opens outwards, and all tiles. -/
def wordLists (g : AndOrGraph) (T : List ℕ) (B : ℕ) : (List Seg × List (ℕ × ℕ)) × List (ℕ × ℕ) :=
  (((wireRecs g T).flatMap fun r => (recLine B r).consecutivePairs.map fun x => (x, r.2),
    ((List.range g.vertices.length).filter (orVertex g)).map (fun t => (midCol g T t, 2 * t)) ++
      (wireRecs g T).flatMap fun r => (recLine B r).tail.dropLast),
    (wireRecs g T).flatMap (recLine B))

/-- The number of points of a wire is at most this number. -/
def wordBudget (g : AndOrGraph) (T : List ℕ) : ℕ := 2 * T.length + 2 * g.vertices.length + 1

/-- Pairs of neighbouring tiles; the door between them opens into the second one. -/
def openings (g : AndOrGraph) (T : List ℕ) (B : ℕ) (c : List Bool) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((wireRecs g T).zip c).flatMap fun x =>
    (recLine B x.1).consecutivePairs.map fun p => if x.2 then (p.2, p.1) else p

/-- The door at the side `s` of `p` opens into `p`. -/
def opensTest (p : ℕ × ℕ) (s : Side) (x : (ℕ × ℕ) × (ℕ × ℕ)) : Bool := decide (x.2 = p) && nextTest p s x.1

/-- The sides of `p` at which a door opens into `p`. -/
def openSides (O : List ((ℕ × ℕ) × (ℕ × ℕ))) (p : ℕ × ℕ) : Four :=
  (O.any (opensTest p .left), O.any (opensTest p .right), O.any (opensTest p .bottom),
    O.any (opensTest p .top))

/-- The kind of a tile and the ports that open into it. -/
def tileState (E : List Seg) (N : List (ℕ × ℕ)) (O : List ((ℕ × ℕ) × (ℕ × ℕ))) (p : ℕ × ℕ) : Key × Four :=
  (tileKey E N p, (tileKey E N p).mask (openSides O p).get)

/-- The resting state of all doors. -/
def restDoor (E : List Seg) (N : List (ℕ × ℕ)) (O : List ((ℕ × ℕ) × (ℕ × ℕ))) : Ax → Orientation :=
  assemble motionFrame (fun p => (openSides O p).get)
    (fun p => motionRest (tileState E N O p).1 (tileState E N O p).2)

/-- The doors of a word. -/
def wordDoors (w : Word) : List Ax :=
  let L := wordLists w.compile (order w) (wordBudget w.compile (order w))
  doorsOf motionTiles.toTileSet L.1.1 L.1.2 L.2

/-- The placement that belongs to a configuration. -/
def wordPlacement (w : Word) (c : List Bool) : List Orientation :=
  let B := wordBudget w.compile (order w)
  let L := wordLists w.compile (order w) B
  (wordDoors w).map (restDoor L.1.1 L.1.2 (openings w.compile (order w) B c))

/-- The side of `p` at which `q` lies. -/
def sideTo (p q : ℕ × ℕ) : Side :=
  if nextTest p .left q then .left else if nextTest p .right q then .right
    else if nextTest p .bottom q then .bottom else .top

/-- The last inner tile of the wire `e` and the tile of the vertex behind it. If the wire opens towards
its first tile, then the first door is meant, and otherwise the last one. -/
def targetTiles (w : Word) (c : List Bool) (e : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) :=
  let l := recLine (wordBudget w.compile (order w))
    ((wireRecs w.compile (order w)).getD e ((((0, 0), 0), (0, 0)), false))
  let l' := if c.getD e false then l else l.reverse
  (l'.getD 1 (0, 0), l'.getD 0 (0, 0))

/-- **The reduction to DoorReconfiguration.** -/
def reduceReconfiguration (x : PlaneWordAndOrNCL.Instance) : ReconfigurationInstance :=
  ⟨(wordDoors x.word).map (Ax.toThreshold 4), wordPlacement x.word x.initial,
    wordPlacement x.word x.target⟩

/-- The orientation of a port door that opens into an inner tile of a wire. -/
def goalOf (k : Key) (s : Side) : Orientation := motionRest k (WireTiles.single s) (motionFrame.port s)

/-- **The reduction to DoorReplacement.** -/
def reduceReplacement (x : PlaneWordAndOrNCLEdge.Instance) : ReplacementInstance :=
  let L := wordLists x.word.compile (order x.word) (wordBudget x.word.compile (order x.word))
  let t := targetTiles x.word x.initial x.edge
  let s := sideTo t.1 t.2
  ⟨(wordDoors x.word).map (Ax.toThreshold 4), wordPlacement x.word x.initial,
    (wordDoors x.word).idxOf (motionFrame.shift t.1 (motionFrame.port s)),
    goalOf (tileKey L.1.1 L.1.2 t.1) s⟩

/-! ### The lists are the lists of the plan -/

section Lists

variable {w : Word} (h : w.ValidPlane)
include h

/-- The path of an edge. -/
abbrev wordPath (w : Word) (e : ℕ) : List (ℕ × ℕ) :=
  planPath (w.compile.portVertex · false) (w.compile.portVertex · true) (order w).idxOf
    (midCol w.compile (order w)) e

theorem order_length : (order w).length = w.compile.edgeCount := by
  obtain ⟨I, -⟩ := orderInv h.1 h.2.1
  have hp : (order w).Perm (List.range w.compile.edgeCount) := by
    rw [List.perm_ext_iff_of_nodup I.nodup List.nodup_range]
    intro e
    rw [I.mem, List.mem_range]; rfl
  simpa using hp.length_eq

theorem midCol_lt {t : ℕ} (ht : t < w.compile.vertices.length) :
    midCol w.compile (order w) t < (order w).length := by
  obtain ⟨l, c, r, hm, h1, -⟩ := (colouredPlan h).star t ht
  obtain ⟨I, -⟩ := orderInv h.1 h.2.1
  rw [h1]
  exact List.idxOf_lt_length_iff.2 ((I.mem c).2 hm.2.1)

theorem recLine_eq {e : ℕ} (he : e < w.compile.edgeCount) {r : WireRec}
    (hr : r = ((((midCol w.compile (order w) (w.compile.portVertex e false), w.compile.portVertex e false),
      (order w).idxOf e), (w.compile.portVertex e true,
        midCol w.compile (order w) (w.compile.portVertex e true))), blueEdge w.compile e)) :
    recLine (wordBudget w.compile (order w)) r = wordPath w e := by
  subst hr
  have P := colouredPlan h
  have hl := P.lt e he
  have h1 := midCol_lt h (hl.1.trans hl.2)
  have h2 := midCol_lt h hl.2
  have h3 : (order w).idxOf e < (order w).length := by
    obtain ⟨I, -⟩ := orderInv h.1 h.2.1
    exact List.idxOf_lt_length_iff.2 ((I.mem e).2 he)
  unfold recLine wordPath planPath line
  congr 1
  set k := lineLength _ _ _ _ _ with hk
  have hle : k ≤ wordBudget w.compile (order w) := by
    rw [hk]; unfold lineLength gap wordBudget; dsimp only; omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  rw [hd, List.range_add, List.filter_append]
  rw [List.filter_eq_self.2 fun j hj => decide_eq_true (List.mem_range.1 hj),
    List.filter_eq_nil_iff.2 fun j hj => ?_, List.append_nil]
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hj
  simp

theorem wordLists_eq : wordLists w.compile (order w) (wordBudget w.compile (order w)) =
    ((planSegs w.compile.edgeCount (w.compile.portVertex · false) (w.compile.portVertex · true)
        (order w).idxOf (midCol w.compile (order w)) (blueEdge w.compile),
      planNands w.compile.edgeCount w.compile.vertices.length (w.compile.portVertex · false)
        (w.compile.portVertex · true) (order w).idxOf (midCol w.compile (order w)) (orVertex w.compile)),
      planTiles w.compile.edgeCount (w.compile.portVertex · false) (w.compile.portVertex · true)
        (order w).idxOf (midCol w.compile (order w))) := by
  have key {β : Type} (f g : List (ℕ × ℕ) → Bool → List β) (hfg : f = g) :
      (wireRecs w.compile (order w)).flatMap (fun r => f (recLine (wordBudget w.compile (order w)) r) r.2) =
        (List.range w.compile.edgeCount).flatMap fun e => g (wordPath w e) (blueEdge w.compile e) := by
    subst hfg
    rw [wireRecs, List.flatMap_map, order_length h]
    refine List.flatMap_congr fun e he => ?_
    rw [recLine_eq h (List.mem_range.1 he) rfl]
  unfold wordLists planSegs planNands planTiles
  rw [key (fun l b => l.consecutivePairs.map fun x => (x, b)) _ rfl,
    key (fun l _ => l.tail.dropLast) _ rfl, key (fun l _ => l) _ rfl]

theorem wireTiles_word : WireTiles motionTiles (fun e : Fin w.compile.edgeCount => wordPath w e)
    (wordLists w.compile (order w) (wordBudget w.compile (order w))).1.1
    (wordLists w.compile (order w) (wordBudget w.compile (order w))).1.2
    (wordLists w.compile (order w) (wordBudget w.compile (order w))).2 := by
  rw [wordLists_eq h]; exact (colouredPlan h).wireTiles

theorem legalDirs_word {c : Fin w.compile.edgeCount → Bool} :
    LegalDirs (fun e : Fin w.compile.edgeCount => wordPath w e)
      (wordLists w.compile (order w) (wordBudget w.compile (order w))).1.1
      (wordLists w.compile (order w) (wordBudget w.compile (order w))).1.2 c ↔
      w.compile.graph.Legal c := by
  rw [wordLists_eq h]; exact legalDirs_iff_legal h

theorem openSides_get {c : List Bool} (hc : c.length = w.compile.edgeCount) (p : ℕ × ℕ) (s : Side) :
    (openSides (openings w.compile (order w) (wordBudget w.compile (order w)) c) p).get s =
      cut (fun e : Fin w.compile.edgeCount => wordPath w e)
        (full (fun e : Fin w.compile.edgeCount => wordPath w e) (w.compile.config c)) p s := by
  have e1 : (openSides (openings w.compile (order w) (wordBudget w.compile (order w)) c) p).get s =
      (openings w.compile (order w) (wordBudget w.compile (order w)) c).any (opensTest p s) := by
    cases s <;> rfl
  have hlen : (wireRecs w.compile (order w)).length = w.compile.edgeCount := by
    rw [wireRecs, List.length_map, List.length_range, order_length h]
  have hcl (e : Fin w.compile.edgeCount) : (e : ℕ) < c.length := by rw [hc]; exact e.2
  have hmem {x : (ℕ × ℕ) × (ℕ × ℕ)} :
      x ∈ openings w.compile (order w) (wordBudget w.compile (order w)) c ↔
        ∃ e : Fin w.compile.edgeCount, (w.compile.config c e = true ∧ Adj (wordPath w e) x.2 x.1) ∨
          (w.compile.config c e = false ∧ Adj (wordPath w e) x.1 x.2) := by
    have hr (e : Fin w.compile.edgeCount) (he : (e : ℕ) < (wireRecs w.compile (order w)).length) :
        recLine (wordBudget w.compile (order w)) (wireRecs w.compile (order w))[(e : ℕ)] = wordPath w e :=
      recLine_eq h e.2 (by simp only [wireRecs, List.getElem_map, List.getElem_range])
    have hb (e : Fin w.compile.edgeCount) : w.compile.config c e = (c)[(e : ℕ)]'(hcl e) :=
      List.getD_eq_getElem _ _ (hcl e)
    simp only [openings, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨⟨r, b⟩, hrb, q, hq, rfl⟩
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hrb
      rw [List.getElem?_zip_eq_some] at hi
      obtain ⟨a1, a2⟩ := List.getElem?_eq_some_iff.1 hi.1
      obtain ⟨b1, b2⟩ := List.getElem?_eq_some_iff.1 hi.2
      refine ⟨⟨i, hlen ▸ a1⟩, ?_⟩
      rw [hb, ← hr ⟨i, hlen ▸ a1⟩ a1]
      simp only at b2 ⊢
      simp only [a2, b2, adj_iff]
      cases b
      · exact .inr ⟨rfl, by simpa using hq⟩
      · exact .inl ⟨rfl, by simpa using hq⟩
    · rintro ⟨e, he⟩
      have he1 : (e : ℕ) < (wireRecs w.compile (order w)).length := by rw [hlen]; exact e.2
      refine ⟨((wireRecs w.compile (order w))[(e : ℕ)], (c)[(e : ℕ)]'(hcl e)),
        List.mem_iff_getElem?.2 ⟨e, List.getElem?_zip_eq_some.2
          ⟨List.getElem?_eq_getElem he1, List.getElem?_eq_getElem _⟩⟩, ?_⟩
      simp only [hr e he1, ← hb e]
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨(x.2, x.1), adj_iff.1 h2, by rw [h1]; rfl⟩
      · exact ⟨(x.1, x.2), adj_iff.1 h2, by rw [h1]; rfl⟩
  have W := wireTiles_word h
  rw [e1, Bool.eq_iff_iff, cut_iff, List.any_eq_true]
  constructor
  · rintro ⟨⟨y, p'⟩, hx, ht⟩
    simp only [opensTest, Bool.and_eq_true, decide_eq_true_eq, nextTest_iff] at ht
    obtain ⟨rfl, hs⟩ := ht
    obtain ⟨e, ⟨h1, j, a, b⟩ | ⟨h1, j, a, b⟩⟩ := hmem.1 hx
    · have hj : j + 1 < (wordPath w e).length := idx_lt b
      refine ⟨e, y, j, hs, .inl ⟨a, b, ?_⟩⟩
      rw [full, ite_eq_left h1]
      change j < (wordPath w e).length - 1; omega
    · refine ⟨e, y, j, hs, .inr ⟨b, a, ?_⟩⟩
      rw [full, h1]; simp
  · rintro ⟨e, y, j, hs, ⟨a, b, hj⟩ | ⟨a, b, hj⟩⟩
    · have hce : w.compile.config c e = true := by
        by_contra hce
        rw [full, ite_eq_right hce] at hj; omega
      exact ⟨(y, p), hmem.2 ⟨e, .inl ⟨hce, j, a, b⟩⟩, by
        simp [opensTest, nextTest_iff, hs]⟩
    · have hce : w.compile.config c e = false := by
        by_contra hce
        have ha : j + 1 < (wordPath w e).length := idx_lt a
        rw [full, ite_eq_left (by simpa using hce)] at hj
        change (wordPath w e).length - 1 ≤ j at hj; omega
      exact ⟨(y, p), hmem.2 ⟨e, .inr ⟨hce, j, b, a⟩⟩, by
        simp [opensTest, nextTest_iff, hs]⟩

/-- The computed placement is the resting state. -/
theorem restDoor_eq {c : List Bool} (hc : c.length = w.compile.edgeCount) :
    restDoor (wordLists w.compile (order w) (wordBudget w.compile (order w))).1.1
      (wordLists w.compile (order w) (wordBudget w.compile (order w))).1.2
      (openings w.compile (order w) (wordBudget w.compile (order w)) c) =
      resting motionTiles (wordLists w.compile (order w) (wordBudget w.compile (order w))).1.1
        (wordLists w.compile (order w) (wordBudget w.compile (order w))).1.2
        (cut (fun e : Fin w.compile.edgeCount => wordPath w e)
          (full (fun e : Fin w.compile.edgeCount => wordPath w e) (w.compile.config c))) := by
  have e : (fun p => (openSides (openings w.compile (order w) (wordBudget w.compile (order w)) c) p).get) =
      cut (fun e : Fin w.compile.edgeCount => wordPath w e)
        (full (fun e : Fin w.compile.edgeCount => wordPath w e) (w.compile.config c)) :=
    funext fun p => funext fun s => openSides_get h hc p s
  have e' (p : ℕ × ℕ) := congrFun e p
  unfold restDoor resting tileState
  simp only [e']
  rfl

end Lists

/-! ### Correctness -/

theorem readList_map {L : ℕ} {A : List Ax} {o : Ax → Orientation} :
    (readList (A.map o) : Placement (A.map (Ax.toThreshold L))) = place L A o := by
  funext i
  have hi : (i : ℕ) < A.length := by simpa using i.2
  rw [readList, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
  rfl

theorem place_eq_iff {L : ℕ} {A : List Ax} {o o' : Ax → Orientation} :
    place L A o = place L A o' ↔ ∀ a ∈ A, o a = o' a := by
  constructor
  · intro h a ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    exact congrFun h ⟨i, by simpa using hi⟩
  · exact fun h => funext fun i => h _ (List.get_mem _ _)

theorem turns_iff {w : Word} (h : w.ValidPlane) {c c' : Fin w.compile.edgeCount → Bool} :
    ReflTransGen (TurnStep (fun e : Fin w.compile.edgeCount => wordPath w e)
      (wordLists w.compile (order w) (wordBudget w.compile (order w))).1.1
      (wordLists w.compile (order w) (wordBudget w.compile (order w))).1.2) c c' ↔
      w.compile.graph.Reachable c c' := by
  have : TurnStep (fun e : Fin w.compile.edgeCount => wordPath w e)
      (wordLists w.compile (order w) (wordBudget w.compile (order w))).1.1
      (wordLists w.compile (order w) (wordBudget w.compile (order w))).1.2 = w.compile.graph.Step := by
    funext c c'
    exact propext (and_congr (legalDirs_word h) (and_congr (legalDirs_word h) Iff.rfl))
  rw [this]

theorem wordDoors_nodup (w : Word) : (wordDoors w).Nodup := List.nodup_dedup _

/-- **DoorReconfiguration.** -/
theorem reduceReconfiguration_mem_iff {x : PlaneWordAndOrNCL.Instance} (h : x.word.ValidPlane)
    (hi : x.initial.length = x.word.compile.edgeCount) (ht : x.target.length = x.word.compile.edgeCount)
    (li : x.word.compile.graph.Legal (x.word.compile.config x.initial))
    (lt : x.word.compile.graph.Legal (x.word.compile.config x.target)) :
    x ∈ PlaneWordAndOrNCL ↔ reduceReconfiguration x ∈ DoorReconfiguration := by
  have W := wireTiles_word h
  have hnd := wordDoors_nodup x.word
  have hL : (0 : ℕ) < 4 := by decide
  have left : x ∈ PlaneWordAndOrNCL ↔
      x.word.compile.graph.Reachable (x.word.compile.config x.initial) (x.word.compile.config x.target) :=
    ⟨fun hx => hx.2.2.2.2.2.2, fun hr => ⟨h.1, h.2.1, h.2.2.1, hi, ht, li, hr⟩⟩
  rw [left, ← turns_iff h, ← W.gsteps_iff_turns ((legalDirs_word h).2 li) ((legalDirs_word h).2 lt)]
  have lo := W.legal_resting_cut ((legalDirs_word h).2 li)
  have es := restDoor_eq h hi
  have et := restDoor_eq h ht
  unfold DoorReconfiguration reduceReconfiguration wordPlacement
  simp only [Set.mem_ofPred_eq, es, et, readList_map, List.length_map, true_and]
  constructor
  · rintro ⟨o, ho, hr⟩
    refine ⟨valid_map hL hnd, (legal_place hL hnd _).2 lo, ?_⟩
    rw [← (place_eq_iff (L := 4) (A := wordDoors x.word)).2 ho]
    exact reaches_of_gsteps hL hnd hr
  · rintro ⟨-, -, hr⟩
    obtain ⟨o, ho, hr⟩ := gsteps_of_reaches hL hnd lo hr
    exact ⟨o, place_eq_iff.1 ho, hr⟩

theorem sideTo_eq {p q : ℕ × ℕ} {s : Side} (h : Next p s q) : sideTo p q = s := by
  have key {t : Side} (ht : t ≠ s) : ¬ nextTest p t q = true := fun hc =>
    ht ((nextTest_iff.1 hc).side_unique h)
  have hs : nextTest p s q = true := nextTest_iff.2 h
  unfold sideTo
  cases s
  · rw [ite_eq_left hs]
  · rw [ite_eq_right (key (by decide)), ite_eq_left hs]
  · rw [ite_eq_right (key (by decide)), ite_eq_right (key (by decide)), ite_eq_left hs]
  · rw [ite_eq_right (key (by decide)), ite_eq_right (key (by decide)), ite_eq_right (key (by decide))]

/-- **DoorReplacement.** -/
theorem reduceReplacement_mem_iff {x : PlaneWordAndOrNCLEdge.Instance} (h : x.word.ValidPlane)
    (hi : x.initial.length = x.word.compile.edgeCount)
    (li : x.word.compile.graph.Legal (x.word.compile.config x.initial))
    (he : x.edge < x.word.compile.edgeCount) :
    x ∈ PlaneWordAndOrNCLEdge ↔ reduceReplacement x ∈ DoorReplacement := by
  have W := wireTiles_word h
  have hnd := wordDoors_nodup x.word
  have hL : (0 : ℕ) < 4 := by decide
  have left : x ∈ PlaneWordAndOrNCLEdge ↔
      x.word.compile.graph.CanReverse (x.word.compile.config x.initial) ⟨x.edge, he⟩ :=
    ⟨fun hx => hx.2.2.choose_spec.2.2.2, fun hr => ⟨h.1, h.2.1, he, h.2.2.1, hi, li, hr⟩⟩
  have hld := (legalDirs_word h).2 li
  have lo := W.legal_resting_cut hld
  have es := restDoor_eq h hi
  have hl := W.long ⟨x.edge, he⟩
  simp only at hl
  have hcfg : x.initial.getD x.edge false = x.word.compile.config x.initial ⟨x.edge, he⟩ := rfl
  have hrec : recLine (wordBudget x.word.compile (order x.word))
      ((wireRecs x.word.compile (order x.word)).getD x.edge ((((0, 0), 0), (0, 0)), false)) =
        wordPath x.word x.edge := by
    refine recLine_eq h he ?_
    have : x.edge < (wireRecs x.word.compile (order x.word)).length := by
      rw [wireRecs, List.length_map, List.length_range, order_length h]; exact he
    rw [List.getD_eq_getElem _ _ this]
    simp only [wireRecs, List.getElem_map, List.getElem_range]
  -- the door that has to be moved
  obtain ⟨z, s, hz, hd, hcases⟩ : ∃ z s, (targetTiles x.word x.initial x.edge).1 = z ∧
      motionFrame.shift z (motionFrame.port s) ∈ wordDoors x.word ∧
      sideTo z (targetTiles x.word x.initial x.edge).2 = s ∧
      ((∃ o, o (motionFrame.shift z (motionFrame.port s)) =
          goalOf (tileKey (wordLists x.word.compile (order x.word)
            (wordBudget x.word.compile (order x.word))).1.1 (wordLists x.word.compile (order x.word)
              (wordBudget x.word.compile (order x.word))).1.2 z) s ∧
        ReflTransGen (GStep 4 (wordDoors x.word)) (resting motionTiles
          (wordLists x.word.compile (order x.word) (wordBudget x.word.compile (order x.word))).1.1
          (wordLists x.word.compile (order x.word) (wordBudget x.word.compile (order x.word))).1.2
          (cut (fun e : Fin x.word.compile.edgeCount => wordPath x.word e)
            (full (fun e : Fin x.word.compile.edgeCount => wordPath x.word e)
              (x.word.compile.config x.initial)))) o) ↔
        ∃ c', ReflTransGen (TurnStep (fun e : Fin x.word.compile.edgeCount => wordPath x.word e)
          (wordLists x.word.compile (order x.word) (wordBudget x.word.compile (order x.word))).1.1
          (wordLists x.word.compile (order x.word) (wordBudget x.word.compile (order x.word))).1.2)
            (x.word.compile.config x.initial) c' ∧
          c' ⟨x.edge, he⟩ ≠ x.word.compile.config x.initial ⟨x.edge, he⟩) := by
    cases hc : x.word.compile.config x.initial ⟨x.edge, he⟩
    · -- the last door
      obtain ⟨p, q, s, h0, h1, h2, h3⟩ := W.exists_door ⟨x.edge, he⟩
        (j := (wordPath x.word x.edge).length - 2) (by simp only; omega)
      simp only at h0 h1
      have ht : targetTiles x.word x.initial x.edge = (p, q) := by
        unfold targetTiles
        simp only [hrec, hcfg, hc, Bool.false_eq_true, ite_false]
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_reverse (by omega),
          List.getElem?_reverse (by omega),
          show (wordPath x.word x.edge).length - 1 - 1 = (wordPath x.word x.edge).length - 2 by omega,
          show (wordPath x.word x.edge).length - 1 - 0 = (wordPath x.word x.edge).length - 2 + 1 by omega,
          h0, h1]
        rfl
      refine ⟨p, s, by rw [ht], h3, by rw [ht]; exact sideTo_eq h2, ?_⟩
      rw [← hc]
      exact W.replace_last hld hc (by simp only; omega) h0 h1 h2
    · -- the first door
      obtain ⟨p, q, s, h0, h1, h2, h3⟩ := W.exists_door ⟨x.edge, he⟩ (j := 0) (by simp only; omega)
      simp only at h0 h1
      have ht : targetTiles x.word x.initial x.edge = (q, p) := by
        unfold targetTiles
        simp only [hrec, hcfg, hc, ite_true]
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, h0]
        rw [show (1 : ℕ) = 0 + 1 from rfl, h1]
        rfl
      have hsh : motionFrame.shift p (motionFrame.port s) = motionFrame.shift q (motionFrame.port s.opp) :=
        shift_port h2
      refine ⟨q, s.opp, by rw [ht], ?_, by rw [ht]; exact sideTo_eq h2.symm, ?_⟩
      · rw [← hsh]; exact h3
      · rw [← hc, ← hsh]
        exact W.replace_first hld hc h0 h1 h2
  obtain ⟨hs, hiff⟩ := hcases
  rw [left]
  unfold ConstraintGraph.CanReverse
  simp only [← turns_iff h]
  rw [← hiff]
  have hidx : (wordDoors x.word).idxOf (motionFrame.shift z (motionFrame.port s)) < (wordDoors x.word).length :=
    List.idxOf_lt_length_iff.2 hd
  have hget (o : Ax → Orientation) (hlt : (wordDoors x.word).idxOf (motionFrame.shift z (motionFrame.port s)) <
      ((wordDoors x.word).map (Ax.toThreshold 4)).length) :
      place 4 (wordDoors x.word) o ⟨_, hlt⟩ = o (motionFrame.shift z (motionFrame.port s)) := by
    change o ((wordDoors x.word)[(wordDoors x.word).idxOf (motionFrame.shift z (motionFrame.port s))]'hidx) = _
    rw [List.getElem_idxOf]
  unfold DoorReplacement reduceReplacement wordPlacement
  simp only [Set.mem_ofPred_eq, es, readList_map, List.length_map, true_and, hz, hs]
  constructor
  · rintro ⟨o, ho, hr⟩
    exact ⟨valid_map hL hnd, (legal_place hL hnd _).2 lo, by simpa using hidx, place 4 (wordDoors x.word) o,
      reaches_of_gsteps hL hnd hr, by rw [hget]; exact ho⟩
  · rintro ⟨-, -, hlt, p, hr, hp⟩
    obtain ⟨o, rfl, hr'⟩ := gsteps_of_reaches hL hnd lo hr
    exact ⟨o, by rw [← hget o (by simpa using hidx)]; exact hp, hr'⟩

theorem reduceReplacement_axis (x : PlaneWordAndOrNCLEdge.Instance) :
    ∀ d ∈ (reduceReplacement x).thresholds, d.IsAxisParallel 4 := by
  intro d hd
  obtain ⟨e, -, rfl⟩ := List.mem_map.1 hd
  exact e.axis

end Doors.Tiles
