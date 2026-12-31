module

public import SigmaModel.Statements.Cal.Forward
public import SigmaModel.Proofs.Cal.ForwardCompose.Parent
public import SigmaModel.Proofs.Hist.Log.Tools
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity

/-!
# The retained regions of `CalForwardCompose`

P2:L4642–4643. From the terminal request the regions are built level by level towards the
microscopic grid: a neighbourhood of radius `ρ k` at depth `k`, then the children. Every point of
a region lies within `ext k` of a descendant of the request, so its ancestor on the end grid stays
within a fixed multiple of the first radius and the regions have size `O(L^{2k})` per request
point.
-/

public section

namespace SigmaModel.CalForwardCompose

open Compact Cal

noncomputable section

/-- The distance of a region at depth `k` from the descendants of the request. -/
@[expose] def ext (L : ℕ) (ρ : ℕ → ℕ) : ℕ → ℕ
  | 0 => 2 * ρ 0
  | k + 1 => L * ext L ρ k + 6 * L + ρ (k + 1)

/-- The diameter of the set of descendants of one site, `k` levels down. -/
@[expose] def spread (L : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => L * spread L k + 6 * L

theorem spread_le_ext (L : ℕ) (ρ : ℕ → ℕ) (k : ℕ) : spread L k ≤ ext L ρ k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have := Nat.mul_le_mul_left L ih
    simp only [spread, ext]
    omega

theorem spread_le {L : ℕ} (hL : 10 ≤ L) (k : ℕ) : spread L k + 7 ≤ 7 * L ^ k := by
  induction k with
  | zero => simp [spread]
  | succ k ih =>
    have h := Nat.mul_le_mul_left L ih
    have e : L * (7 * L ^ k) = 7 * L ^ (k + 1) := by ring
    rw [Nat.mul_add] at h
    simp only [spread]
    omega

theorem ext_le {L Q : ℕ} (hL : 10 ≤ L) {ρ : ℕ → ℕ} (hρ : ∀ k, ρ k ≤ Q * 4 ^ k) (k : ℕ) :
    ext L ρ k + (2 * Q + 12) * 4 ^ k ≤ 2 * (2 * Q + 12) * L ^ k := by
  set N := 2 * Q + 12 with hN
  induction k with
  | zero =>
    have := hρ 0
    simp only [ext, pow_zero, mul_one] at *
    omega
  | succ k ih =>
    have h4 : 1 ≤ 4 ^ k := Nat.one_le_pow _ _ (by omega)
    have h1 := Nat.mul_le_mul_left L ih
    have h2 := hρ (k + 1)
    have h3 : 6 * L + 4 * Q + 4 * N ≤ N * L := by
      have : 10 * Q ≤ Q * L := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hL
      have e : N * L = 2 * (Q * L) + 12 * L := by rw [hN]; ring
      omega
    have h5 : 6 * L + (4 * Q + 4 * N) * 4 ^ k ≤ N * L * 4 ^ k := by
      calc 6 * L + (4 * Q + 4 * N) * 4 ^ k
          ≤ 6 * L * 4 ^ k + (4 * Q + 4 * N) * 4 ^ k :=
            Nat.add_le_add_right (Nat.le_mul_of_pos_right _ h4) _
        _ = (6 * L + 4 * Q + 4 * N) * 4 ^ k := by ring
        _ ≤ N * L * 4 ^ k := Nat.mul_le_mul_right _ h3
    have e1 : Q * 4 ^ (k + 1) = 4 * Q * 4 ^ k := by ring
    have e2 : N * 4 ^ (k + 1) = 4 * N * 4 ^ k := by ring
    have e3 : L * (ext L ρ k + N * 4 ^ k) = L * ext L ρ k + N * L * 4 ^ k := by ring
    have e4 : L * (2 * N * L ^ k) = 2 * N * L ^ (k + 1) := by ring
    have e5 : (4 * Q + 4 * N) * 4 ^ k = 4 * Q * 4 ^ k + 4 * N * 4 ^ k := by ring
    simp only [ext]
    omega

theorem card_face_le {R K : ℕ} [NeZero R] (hK : 0 < K) (y : Site (R/K) (R/K)) :
    (faceSites (R := R) (K := K) y).card ≤ (2 * K + 1) ^ 2 := by
  have hside (i : Fin 2) : sideLen y i + 1 ≤ 2 * K + 1 := by
    have := Nat.mod_lt R hK
    unfold sideLen axisWidth
    split_ifs <;> omega
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, sq]
  exact Nat.mul_le_mul (hside 0) (hside 1)

theorem card_incidentSet_le {R K : ℕ} [NeZero R] (hK : 0 < K) (D : Finset (Site (R/K) (R/K))) :
    (incidentSet (R := R) (K := K) D).card ≤ 4 * (2 * K + 1) ^ 2 * D.card := by
  refine Finset.card_biUnion_le.trans ?_
  rw [mul_comm, ← smul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun y _ => ?_
  have h := card_face_le (R := R) hK
  unfold incident
  have u := Finset.card_union_le (α := Site R R)
  refine (u _ _).trans ?_
  refine (Nat.add_le_add_right (u _ _) _).trans ?_
  refine (Nat.add_le_add_right (Nat.add_le_add_right (u _ _) _) _).trans ?_
  have := h y
  have := h (y - step (R/K) (R/K) 0)
  have := h (y - step (R/K) (R/K) 1)
  have := h (y - step (R/K) (R/K) 0 - step (R/K) (R/K) 1)
  omega

theorem mem_neighbourhood {R : ℕ} [NeZero R] {A : Finset (Site R R)} {r : ℕ} {x : Site R R} :
    x ∈ Compact.neighbourhood A r ↔ ∃ y ∈ A, siteDist x y ≤ r := by
  simp [Compact.neighbourhood]

theorem subset_neighbourhood {R : ℕ} [NeZero R] (A : Finset (Site R R)) (r : ℕ) :
    A ⊆ Compact.neighbourhood A r := fun x hx =>
  mem_neighbourhood.mpr ⟨x, hx, by rw [(Bg.PathGeometry.dist_zero_iff x x).mpr rfl]; omega⟩

section Schedule

variable (s : Schedule) (hs : s.Valid) (ref : Bool)

/-- The parent map of the observation `i`. -/
@[expose] def par (i : Fin s.J) (x : s.LevelSite ref i.castSucc) : s.LevelSite ref i.succ :=
  (s.grid hs ref i).index x

/-- The ancestor on the end grid. -/
@[expose] def top : (i : Fin (s.J+1)) → s.LevelSite ref i → s.LevelSite ref (Fin.last s.J) :=
  Fin.reverseInduction (motive := fun i => s.LevelSite ref i → s.LevelSite ref (Fin.last s.J))
    id (fun i next x => next (par s hs ref i x))

theorem top_last (x : s.LevelSite ref (Fin.last s.J)) : top s hs ref (Fin.last s.J) x = x := by
  unfold top
  rw [Fin.reverseInduction_last]
  rfl

theorem top_castSucc (i : Fin s.J) (x : s.LevelSite ref i.castSucc) :
    top s hs ref i.castSucc x = top s hs ref i.succ (par s hs ref i x) := by
  unfold top
  rw [Fin.reverseInduction_castSucc]

private theorem par_contract {i : Fin s.J} (h : GoodGrid (s.grid hs ref i))
    (u v : s.LevelSite ref i.castSucc) :
    s.L * siteDist (par s hs ref i u) (par s hs ref i v) ≤ siteDist u v + 6 * s.L :=
  parent_contract h u v

private theorem par_expand {i : Fin s.J} (h : GoodGrid (s.grid hs ref i))
    (u v : s.LevelSite ref i.castSucc) :
    siteDist u v ≤ s.L * siteDist (par s hs ref i u) (par s hs ref i v) + 6 * s.L :=
  parent_expand h u v

private theorem par_surjective {i : Fin s.J} (h : GoodGrid (s.grid hs ref i)) :
    Function.Surjective (par s hs ref i) :=
  parent_surjective h

/-- The literal fold of `ancestor`, started at the microscopic grid. -/
private def fold (m : ℕ) (a : ℕ × ℕ) : ℕ × ℕ :=
  (List.range m).foldl (fun a k =>
    let l := 0 + k
    let r := s.sideAt ref l - s.L * s.sideAt ref (l + 1)
    (axisIndex s.L r a.1, axisIndex s.L r a.2)) a

private theorem fold_succ (m : ℕ) (a : ℕ × ℕ) :
    fold s ref (m + 1) a =
      (axisIndex s.L (s.sideAt ref m - s.L * s.sideAt ref (m + 1)) (fold s ref m a).1,
       axisIndex s.L (s.sideAt ref m - s.L * s.sideAt ref (m + 1)) (fold s ref m a).2) := by
  unfold fold
  rw [List.range_succ, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add]

private theorem ancestor_eq (j : Fin (s.J+1)) (x : s.LevelSite ref 0) :
    Cal.ancestor s ref 0 j x =
      (((fold s ref j.val (x.1.val, x.2.val)).1 : ZMod (s.sideAt ref j)),
       ((fold s ref j.val (x.1.val, x.2.val)).2 : ZMod (s.sideAt ref j))) := rfl

variable [∀ i : Fin (s.J+1), NeZero (s.sideAt ref i)]
  (hg : ∀ i : Fin s.J, GoodGrid (s.grid hs ref i))

include hg

private theorem fold_lt (x : s.LevelSite ref 0) (m : ℕ) (hm : m < s.J+1) :
    (fold s ref m (x.1.val, x.2.val)).1 < s.sideAt ref m ∧
      (fold s ref m (x.1.val, x.2.val)).2 < s.sideAt ref m := by
  induction m with
  | zero =>
    have : NeZero (s.sideAt ref 0) := inferInstanceAs
      (NeZero (s.sideAt ref ((0 : Fin (s.J+1)) : ℕ)))
    exact ⟨ZMod.val_lt x.1, ZMod.val_lt x.2⟩
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have h := hg ⟨m, by omega⟩
    have hF := fine_eq h
    have h1' := hF ▸ (show (fold s ref m (x.1.val, x.2.val)).1
      < (s.grid hs ref ⟨m, by omega⟩).fine from h1)
    have h2' := hF ▸ (show (fold s ref m (x.1.val, x.2.val)).2
      < (s.grid hs ref ⟨m, by omega⟩).fine from h2)
    rw [fold_succ]
    exact ⟨(axisIndex_bounds h.2.2.1 h.2.2.2 h1').1, (axisIndex_bounds h.2.2.1 h.2.2.2 h2').1⟩

theorem ancestor_succ (i : Fin s.J) (x : s.LevelSite ref 0) :
    Cal.ancestor s ref 0 i.succ x = par s hs ref i (Cal.ancestor s ref 0 i.castSucc x) := by
  obtain ⟨h1, h2⟩ := fold_lt s hs ref hg x i.val (by omega)
  have e1 := ZMod.val_natCast_of_lt h1
  have e2 := ZMod.val_natCast_of_lt h2
  rw [ancestor_eq, ancestor_eq]
  simp only [Fin.val_succ, Fin.val_castSucc]
  rw [fold_succ]
  change _ = ((axisIndex s.L (s.sideAt ref i.val - s.L * s.sideAt ref (i.val + 1))
      (((fold s ref i.val (x.1.val, x.2.val)).1 : ZMod (s.sideAt ref i.val))).val :
        ZMod (s.sideAt ref (i.val + 1))),
    (axisIndex s.L (s.sideAt ref i.val - s.L * s.sideAt ref (i.val + 1))
      (((fold s ref i.val (x.1.val, x.2.val)).2 : ZMod (s.sideAt ref i.val))).val :
        ZMod (s.sideAt ref (i.val + 1))))
  rw [e1, e2]

omit hg in
theorem ancestor_zero (x : s.LevelSite ref 0) : Cal.ancestor s ref 0 0 x = x := by
  have : NeZero (s.sideAt ref 0) := inferInstanceAs
    (NeZero (s.sideAt ref ((0 : Fin (s.J+1)) : ℕ)))
  rw [ancestor_eq]
  exact Prod.ext (ZMod.natCast_zmod_val x.1) (ZMod.natCast_zmod_val x.2)

theorem top_ancestor (i : Fin (s.J+1)) (x : s.LevelSite ref 0) :
    top s hs ref i (Cal.ancestor s ref 0 i x) = Cal.ancestor s ref 0 (Fin.last s.J) x := by
  induction i using Fin.reverseInduction with
  | last => rw [top_last]
  | cast i ih => rw [top_castSucc, ← ancestor_succ s hs ref hg, ih]

theorem ancestor_surjective (i : Fin (s.J+1)) :
    Function.Surjective (Cal.ancestor s ref 0 i) := by
  induction i using Fin.induction with
  | zero => exact fun x => ⟨x, ancestor_zero s ref x⟩
  | succ i ih =>
    intro y
    obtain ⟨z, hz⟩ := par_surjective s hs ref (hg i) y
    obtain ⟨x, hx⟩ := ih z
    exact ⟨x, by rw [ancestor_succ s hs ref hg, hx, hz]⟩

omit [∀ i : Fin (s.J+1), NeZero (s.sideAt ref i)] in
theorem top_surjective (i : Fin (s.J+1)) : Function.Surjective (top s hs ref i) := by
  induction i using Fin.reverseInduction with
  | last => exact fun y => ⟨y, top_last s hs ref y⟩
  | cast i ih =>
    intro y
    obtain ⟨z, hz⟩ := ih y
    obtain ⟨x, hx⟩ := par_surjective s hs ref (hg i) z
    exact ⟨x, by rw [top_castSucc, hx, hz]⟩

omit [∀ i : Fin (s.J+1), NeZero (s.sideAt ref i)] in
theorem top_eq_dist (i : Fin (s.J+1)) (u v : s.LevelSite ref i)
    (h : top s hs ref i u = top s hs ref i v) : siteDist u v ≤ spread s.L (s.J - i.val) := by
  induction i using Fin.reverseInduction with
  | last =>
    rw [top_last, top_last] at h
    rw [h, (Bg.PathGeometry.dist_zero_iff v v).mpr rfl]
    exact Nat.zero_le _
  | cast i ih =>
    rw [top_castSucc, top_castSucc] at h
    have h1 := par_expand s hs ref (hg i) u v
    have h2 := Nat.mul_le_mul_left s.L (ih _ _ h)
    have e : s.J - i.castSucc.val = (s.J - i.succ.val) + 1 := by
      simp only [Fin.val_castSucc, Fin.val_succ]
      omega
    rw [e]
    exact h1.trans (Nat.add_le_add_right h2 _)

omit [∀ i : Fin (s.J+1), NeZero (s.sideAt ref i)] in
theorem top_contract (i : Fin (s.J+1)) (u v : s.LevelSite ref i) :
    siteDist (top s hs ref i u) (top s hs ref i v) * s.L ^ (s.J - i.val) ≤
      siteDist u v + spread s.L (s.J - i.val) := by
  induction i using Fin.reverseInduction with
  | last =>
    rw [top_last, top_last]
    simp [spread]
  | cast i ih =>
    have h1 := par_contract s hs ref (hg i) u v
    have h2 := Nat.mul_le_mul_left s.L (ih (par s hs ref i u) (par s hs ref i v))
    have e : s.J - i.castSucc.val = (s.J - i.succ.val) + 1 := by
      simp only [Fin.val_castSucc, Fin.val_succ]
      omega
    rw [top_castSucc, top_castSucc, e, spread, pow_succ]
    calc _ = s.L * (siteDist (top s hs ref i.succ (par s hs ref i u))
          (top s hs ref i.succ (par s hs ref i v)) * s.L ^ (s.J - i.succ.val)) := by ring
      _ ≤ s.L * (siteDist (par s hs ref i u) (par s hs ref i v)
          + spread s.L (s.J - i.succ.val)) := h2
      _ ≤ _ := by rw [Nat.mul_add]; omega

omit hg

variable (I : Finset (s.LevelSite ref (Fin.last s.J))) (ρ : ℕ → ℕ)

/-- The region at level `i`: its seeds are shared by the simulation. -/
@[expose] def region : (i : Fin (s.J+1)) → Finset (s.LevelSite ref i) :=
  Fin.reverseInduction (motive := fun i => Finset (s.LevelSite ref i))
    (Compact.neighbourhood (Compact.neighbourhood I (ρ 0)) (ρ 0))
    (fun i next => Compact.neighbourhood
      (Finset.univ.filter fun x => par s hs ref i x ∈ next) (ρ (s.J - i.val)))

/-- The set at level `i` where the two runs have to agree. -/
@[expose] def need : (i : Fin (s.J+1)) → Finset (s.LevelSite ref i) :=
  Fin.lastCases (motive := fun i => Finset (s.LevelSite ref i))
    (Compact.neighbourhood I (ρ 0))
    (fun i => Finset.univ.filter fun x => par s hs ref i x ∈ region s hs ref I ρ i.succ)

theorem need_last : need s hs ref I ρ (Fin.last s.J) = Compact.neighbourhood I (ρ 0) := by
  unfold need
  rw [Fin.lastCases_last]

theorem need_castSucc (i : Fin s.J) : need s hs ref I ρ i.castSucc =
    Finset.univ.filter fun x => par s hs ref i x ∈ region s hs ref I ρ i.succ := by
  unfold need
  rw [Fin.lastCases_castSucc]

theorem region_eq (i : Fin (s.J+1)) : region s hs ref I ρ i =
    Compact.neighbourhood (need s hs ref I ρ i) (ρ (s.J - i.val)) := by
  induction i using Fin.lastCases with
  | last =>
    have e : s.J - (Fin.last s.J).val = 0 := by simp
    rw [need_last, e]
    unfold region
    rw [Fin.reverseInduction_last]
  | cast i =>
    rw [need_castSucc]
    conv_lhs => unfold region
    rw [Fin.reverseInduction_castSucc]
    rfl

include hg

theorem region_near (i : Fin (s.J+1)) : ∀ z ∈ region s hs ref I ρ i,
    ∃ u, top s hs ref i u ∈ I ∧ siteDist z u ≤ ext s.L ρ (s.J - i.val) := by
  induction i using Fin.reverseInduction with
  | last =>
    intro z hz
    rw [region_eq, need_last] at hz
    obtain ⟨y, hy, hzy⟩ := mem_neighbourhood.mp hz
    obtain ⟨w, hw, hyw⟩ := mem_neighbourhood.mp hy
    refine ⟨w, by rw [top_last]; exact hw, ?_⟩
    have := Bg.PathGeometry.dist_triangle z y w
    have e : s.J - (Fin.last s.J).val = 0 := by simp
    rw [e] at hzy ⊢
    simp only [ext]
    omega
  | cast i ih =>
    intro z hz
    rw [region_eq, need_castSucc] at hz
    obtain ⟨y, hy, hzy⟩ := mem_neighbourhood.mp hz
    obtain ⟨u', hu', hd⟩ := ih _ (Finset.mem_filter.mp hy).2
    obtain ⟨u, hu2⟩ := par_surjective s hs ref (hg i) u'
    refine ⟨u, by rw [top_castSucc, hu2]; exact hu', ?_⟩
    have h1 := par_expand s hs ref (hg i) y u
    rw [hu2] at h1
    have h2 := Nat.mul_le_mul_left s.L hd
    have e : s.J - i.castSucc.val = (s.J - i.succ.val) + 1 := by
      simp only [Fin.val_castSucc, Fin.val_succ]
      omega
    have h3 := Bg.PathGeometry.dist_triangle z y u
    rw [e] at hzy ⊢
    simp only [ext]
    omega

/-- The regions stay above a fixed neighbourhood of the request. -/
theorem region_top {Q radius : ℕ} (hL : 10 ≤ s.L) (hρ : ∀ k, ρ k ≤ Q * 4 ^ k)
    (hr : 2 * (2 * Q + 12) + 7 ≤ radius) (i : Fin (s.J+1)) (z : s.LevelSite ref i)
    (hz : z ∈ region s hs ref I ρ i) :
    top s hs ref i z ∈ Compact.neighbourhood I radius := by
  obtain ⟨u, hu, hd⟩ := region_near s hs ref hg I ρ i z hz
  refine mem_neighbourhood.mpr ⟨_, hu, le_trans ?_ hr⟩
  set k := s.J - i.val with hk
  have h1 := top_contract s hs ref hg i z u
  rw [← hk] at h1
  have h2 := ext_le hL hρ k
  have h3 := spread_le hL k
  have h4 : 0 < s.L ^ k := by positivity
  refine Nat.le_of_mul_le_mul_right ?_ h4
  have e : (2 * (2 * Q + 12) + 7) * s.L ^ k
      = 2 * (2 * Q + 12) * s.L ^ k + 7 * s.L ^ k := by ring
  omega

theorem card_region_le {Q : ℕ} (hL : 10 ≤ s.L) (hρ : ∀ k, ρ k ≤ Q * 4 ^ k)
    (hρ1 : 1 ≤ ρ 0) (i : Fin (s.J+1)) :
    (region s hs ref I ρ i).card ≤
      I.card * (9 * (2 * Q + 12) * s.L ^ (s.J - i.val)) ^ 2 := by
  set k := s.J - i.val with hk
  choose u0 hu0 using top_surjective s hs ref hg i
  have hsub : region s hs ref I ρ i ⊆
      Compact.neighbourhood (I.image u0) (ext s.L ρ k + spread s.L k) := by
    intro z hz
    obtain ⟨u, hu, hd⟩ := region_near s hs ref hg I ρ i z hz
    rw [← hk] at hd
    refine mem_neighbourhood.mpr ⟨u0 (top s hs ref i u), Finset.mem_image_of_mem _ hu, ?_⟩
    have h1 := top_eq_dist s hs ref hg i u (u0 (top s hs ref i u)) (hu0 _).symm
    rw [← hk] at h1
    have h2 := Bg.PathGeometry.dist_triangle z u (u0 (top s hs ref i u))
    omega
  have h1 : 1 ≤ ext s.L ρ k := by
    cases k with
    | zero =>
      simp only [ext]
      omega
    | succ k =>
      simp only [ext]
      omega
  have h2 := spread_le_ext s.L ρ k
  have h3 := ext_le hL hρ k
  have h4 : 1 ≤ s.L ^ k := Nat.one_le_pow _ _ (by omega)
  have h5 : 2 * (ext s.L ρ k + spread s.L k) + 1 ≤ 9 * (2 * Q + 12) * s.L ^ k := by
    have e : 9 * (2 * Q + 12) * s.L ^ k = 4 * (2 * (2 * Q + 12) * s.L ^ k)
        + (2 * Q + 12) * s.L ^ k := by ring
    have : 1 ≤ (2 * Q + 12) * s.L ^ k := Nat.mul_pos (by omega) h4
    omega
  refine (Finset.card_le_card hsub).trans ((HistLog.card_neighbourhood_le _ _).trans ?_)
  exact Nat.mul_le_mul Finset.card_image_le (Nat.pow_le_pow_left h5 2)

end Schedule

end

end SigmaModel.CalForwardCompose
