module

public import SigmaModel.Proofs.Exp.BondTerms.RegionGeometry
public import SigmaModel.Proofs.Exp.BondTerms.OtherLinear
public import SigmaModel.Proofs.Exp.BondTerms.DefectLocal

/-!
# Support of products of up to three local kernels (L1407)
For BondTermsSmall.
-/

public section

namespace SigmaModel.BondTerms

open ObsTorus
open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (X : StepOn 𝕜 n G G')

@[expose] def mBase (g : StepGrid) : RowOf Lattice ⊕ Lattice → Lattice :=
  Sum.elim rowSite (fun Y => g.mat *ᵥ Y)

@[expose] def cBase (g : StepGrid) (r : RowOf Lattice) : Lattice := g.mat *ᵥ rowSite r

@[expose] def nBase (g : StepGrid) (h : RowOf Lattice ⊕ Lattice) : Lattice :=
  g.mat *ᵥ defectBase h

@[expose] noncomputable def hop : ℝ := (cutRange X.M : ℝ) + 3 * X.g.side

@[expose] def NearBase (a : Lattice) (k : ℕ) (x : Lattice) : Prop :=
  euclNorm (x - X.g.mat *ᵥ a) ≤ 2 * X.g.side + k * hop X

theorem NearBase.step {a x y : Lattice} {k : ℕ}
    (h : NearBase X a k x) (hd : euclNorm (y - x) ≤ hop X) :
    NearBase X a (k + 1) y := by
  unfold NearBase at *
  rw [Nat.cast_add, Nat.cast_one]
  linarith [norm_sub_triangle y x (X.g.mat *ᵥ a)]

theorem NearBase.mono {a x : Lattice} {k k' : ℕ} (h : NearBase X a k x) (hk : k ≤ k') :
    NearBase X a k' x := by
  unfold NearBase at *
  have hk' : (k : ℝ) ≤ k' := by exact_mod_cast hk
  have hh : 0 ≤ hop X := by unfold hop; positivity
  linarith [mul_le_mul_of_nonneg_right hk' hh]

private theorem cutRange_small (M : ℕ) : 1000 * (cutRange M : ℝ) ≤ M := by
  have h : 1000 * cutRange M ≤ M := by unfold cutRange; norm_num; omega
  exact_mod_cast h

theorem near_le {a x : Lattice} {k : ℕ} (h : NearBase X a k x) (hk : k ≤ 3)
    (hg : X.g.IsLawful) (hM : 1000 * (X.g.side : ℝ) ≤ X.M) :
    euclNorm (x - X.g.mat *ᵥ a) + 1 ≤ X.M := by
  have hh := h.mono X hk
  unfold NearBase hop at hh
  push_cast at hh
  have hside : (1 : ℝ) ≤ X.g.side := by exact_mod_cast hg.side_pos
  linarith [cutRange_small X.M]

theorem root_near {a : Lattice} {k : ℕ} (hg : X.g.IsLawful) (e f : EdgeOf Lattice)
    (h : NearBase X a k e.1) (he : X.cutO.root e f ≠ 0) : NearBase X a (k+1) f.1 := by
  have hr : placeDist (edgePlace e) (edgePlace f) ≤ cutRange X.M := by
    by_contra hn
    apply he
    change (if placeDist (edgePlace e) (edgePlace f) ≤ (cutRange X.M : ℝ)
      then X.O.root e f else 0) = 0
    rw [ite_eq_right hn]
  apply h.step X
  rw [← neg_sub, euclNorm_neg]
  have hs : (1 : ℝ) ≤ X.g.side := by exact_mod_cast hg.side_pos
  unfold hop
  linarith [fineRoot_base_le e f]

theorem root'_near {a : Lattice} {k : ℕ} (hg : X.g.IsLawful) (e f : EdgeOf Lattice)
    (h : NearBase X a k (X.g.mat *ᵥ e.1)) (he : X.cutO.root' e f ≠ 0) :
    NearBase X a (k+1) (X.g.mat *ᵥ f.1) := by
  have hr : placeDist (X.g.coarsePlace e) (X.g.coarsePlace f) ≤ cutRange X.M := by
    by_contra hn
    apply he
    change (if placeDist (X.g.coarsePlace e) (X.g.coarsePlace f) ≤ (cutRange X.M : ℝ)
      then X.O.root' e f else 0) = 0
    rw [ite_eq_right hn]
  apply h.step X
  rw [← neg_sub, euclNorm_neg, ← Matrix.mulVec_sub, norm_mat hg]
  have hl : (0 : ℝ) < X.g.side := by exact_mod_cast hg.side_pos
  have hh := mul_le_mul_of_nonneg_left (root_base_dist hg e f) hl.le
  rw [mul_add, mul_div_cancel₀ _ hl.ne'] at hh
  unfold hop
  linarith

theorem m_distance (hg : X.g.IsLawful) (h : RowOf Lattice ⊕ Lattice) (r : RowOf Lattice)
    (hr : X.cutO.isoM h r ≠ 0) : euclNorm (mBase X.g h - cBase X.g r) ≤ hop X := by
  cases h with
  | inl e =>
    have hrange : placeDist (edgePlace e.2) (X.g.coarsePlace r.2) ≤ cutRange X.M := by
      by_contra hn
      apply hr
      change (if placeDist (edgePlace e.2) (X.g.coarsePlace r.2) ≤ (cutRange X.M : ℝ)
        then X.O.isoM (Sum.inl e) r else 0) = 0
      rw [ite_eq_right hn]
    have hh := fineM_base_le hg e.2 r.2
    unfold mBase cBase hop
    simp only [Sum.elim_inl, rowSite]
    linarith [Nat.cast_nonneg (α := ℝ) X.g.side]
  | inr Y =>
    have hrange : placeDist (X.g.blockPlace Y) (X.g.coarsePlace r.2) ≤ cutRange X.M := by
      by_contra hn
      apply hr
      change (if placeDist (X.g.blockPlace Y) (X.g.coarsePlace r.2) ≤ (cutRange X.M : ℝ)
        then X.O.isoM (Sum.inr Y) r else 0) = 0
      rw [ite_eq_right hn]
    have hh := coarseM_base_le hg Y r.2
    unfold mBase cBase hop
    simp only [Sum.elim_inr, rowSite]
    rw [← Matrix.mulVec_sub, norm_mat hg]
    linarith

theorem n_distance (hg : X.g.IsLawful) (h : RowOf Lattice ⊕ Lattice) (r : RowOf Lattice)
    (hr : X.cutO.isoN h r ≠ 0) : euclNorm (nBase X.g h - cBase X.g r) ≤ hop X := by
  have hrange : placeDist
      (Sum.elim (fun h : RowOf Lattice => X.g.coarsePlace h.2) X.g.plaquettePlace h)
      (X.g.coarsePlace r.2) ≤ cutRange X.M := by
    by_contra hn
    apply hr
    change (if placeDist
      (Sum.elim (fun h : RowOf Lattice => X.g.coarsePlace h.2) X.g.plaquettePlace h)
        (X.g.coarsePlace r.2) ≤ (cutRange X.M : ℝ)
      then X.O.isoN h r else 0) = 0
    rw [ite_eq_right hn]
  have hl : (0 : ℝ) < X.g.side := by exact_mod_cast hg.side_pos
  have hh := mul_le_mul_of_nonneg_left (defect_base_dist hg h r) hl.le
  rw [mul_add, mul_div_cancel₀ _ hl.ne'] at hh
  unfold nBase cBase hop
  rw [← Matrix.mulVec_sub, norm_mat hg]
  linarith

variable (B : Finset G') {a : Lattice} {o : G'}

open Classical in
theorem near_fine_edge (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : 1000 * (X.g.side : ℝ) ≤ X.M) (ha : X.T'.proj a = o)
    (hB : wide X.g X.T' X.M 1 {o} ⊆ B) (e : EdgeOf Lattice) {k : ℕ}
    (he : NearBase X a k e.1) (hk : k ≤ 3) :
    (X.T.proj e.1, e.2) ∈ X.edges B :=
  fineEdge_mem X.T X.T' hg hc ha e (near_le X he hk hg hM) B hB

theorem near_coarse_edge (hg : X.g.IsLawful) (hM : 1000 * (X.g.side : ℝ) ≤ X.M)
    (ha : X.T'.proj a = o) (hB : wide X.g X.T' X.M 1 {o} ⊆ B)
    (e : EdgeOf Lattice) {k : ℕ} (he : NearBase X a k (X.g.mat *ᵥ e.1)) (hk : k ≤ 3) :
    projEdge X e ∈ X.T'.bondsIn B :=
  coarseEdge_mem X.T' hg ha e (by linarith [near_le X he hk hg hM]) B hB

theorem near_block (hg : X.g.IsLawful) (hM : 1000 * (X.g.side : ℝ) ≤ X.M)
    (ha : X.T'.proj a = o) (hB : wide X.g X.T' X.M 1 {o} ⊆ B)
    (Y : Lattice) {k : ℕ} (hY : NearBase X a k (X.g.mat *ᵥ Y)) (hk : k ≤ 3) :
    X.T'.proj Y ∈ B :=
  hB (coarseSite_mem X.T' hg ha (by linarith [near_le X hY hk hg hM]))

theorem near_plaquette (hg : X.g.IsLawful) (hM : 1000 * (X.g.side : ℝ) ≤ X.M)
    (ha : X.T'.proj a = o) (hB : wide X.g X.T' X.M 1 {o} ⊆ B)
    (Y : Lattice) {k : ℕ} (hY : NearBase X a k (X.g.mat *ᵥ Y)) (hk : k ≤ 3) :
    X.T'.proj Y ∈ X.T'.plaquettesIn B :=
  coarsePlaquette_mem X.T' hg ha (by linarith [near_le X hY hk hg hM]) B hB

end SigmaModel.BondTerms
