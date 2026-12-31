module

public import SigmaModel.Proofs.Exp.CentreChords.LocalExtension
public import SigmaModel.Proofs.Exp.CentreChords.Predictor
public import SigmaModel.Proofs.Exp.CentreChords.Values
public import SigmaModel.Proofs.Exp.CentreChords.Scales
public import SigmaModel.Statements.Obs.Scalar
import SigmaModel.Proofs.Obs.TorusStep.Grid
import SigmaModel.Proofs.Obs.Grid.IndexSpread
import SigmaModel.Proofs.Obs.Energy.PrecisionKernel
import SigmaModel.Proofs.Drift.HighPrediction.Geometry

/-!
# CentreChords (L1347–L1348, L1378–L1405)

The first predictor moment controls the displacement from the parent and the
fine difference with constants uniform in the side. The comparison error is
absorbed by large H. An extension of the output permits using the comparison
at both endpoints even when a bond crosses block boundaries.
-/

public section

open scoped Matrix

namespace SigmaModel.CentreChords

private theorem centre_index_bound {g : StepGrid} (hg : g.IsLawful) (z Y : Lattice) :
    euclNorm (g.index z - Y) ≤ 1 + g.centreDist z Y / g.side := by
  have hl : (0 : ℝ) < g.side := by exact_mod_cast hg.side_pos
  have he : g.blockPlace (g.index z) - g.blockPlace Y =
      2 • (g.mat *ᵥ (g.index z - Y)) := by
    rw [block_place_eq, block_place_eq, Matrix.mulVec_sub]
    abel
  have h := ObsTorus.euclNorm_add_le (-(2 • z - g.blockPlace (g.index z)))
    (2 • z - g.blockPlace Y)
  rw [show -(2 • z - g.blockPlace (g.index z)) + (2 • z - g.blockPlace Y) =
    g.blockPlace (g.index z) - g.blockPlace Y by abel, he, eucl_two,
    ObsTorus.norm_mat hg, ObsTorus.euclNorm_neg, centre_distance, centre_distance] at h
  have hidx := (IndexSpread.proof g hg z z).2.1
  have hh : g.side * euclNorm (g.index z - Y) ≤ g.side + g.centreDist z Y := by linarith
  calc
    _ ≤ ((g.side : ℝ) + g.centreDist z Y) / g.side := (le_div_iff₀ hl).2 (by linarith)
    _ = _ := by rw [add_div, div_self hl.ne']

private theorem exp_moment {c r : ℝ} (hc : 0 < c) (hr : 0 ≤ r) :
    1 + r ≤ (1 + c⁻¹) * Real.exp (c * r) := by
  have h₁ := Real.one_le_exp (mul_nonneg hc.le hr)
  have h₂ := Real.add_one_le_exp (c * r)
  have h₃ : r ≤ c⁻¹ * Real.exp (c * r) := by
    rw [← div_eq_inv_mul, le_div_iff₀ hc]
    linarith
  linarith [show (1 + c⁻¹) * Real.exp (c * r) =
    Real.exp (c * r) + c⁻¹ * Real.exp (c * r) by ring]

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
variable (X : StepOn 𝕜 n G G')

private theorem extended_predictor_moment (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    {c : ℝ} (hc' : 0 < c) (hM : 1000 * (X.g.side : ℝ) ≤ X.M)
    (hu : 0 < X.u) (hu' : X.u' ≤ 2 * X.u) (hu'₀ : 0 < X.u')
    (s : StepState n G G') (o : G') (z : Lattice)
    (ho : X.T'.proj (X.g.index z) = o)
    (hgood : X.IsGood s (wide X.g X.T' X.M 1 {o}))
    (hfar : ¬ X.Near s.m 4 (X.g.blockPlace (X.T'.lift o))) :
    ∀ Y, ‖((extendedState X s o).V (X.T'.proj Y) : Amb n) - s.V o‖ ≤
      (16 * (1 + c⁻¹) * X.u) * Real.exp (c * (X.g.centreDist z Y / X.g.side)) := by
  intro Y
  have h := extended_anchor_bound X.T' o (box_bounds X hg hM).1 s.V
    (b := 4 * X.u') (by positivity)
    (fun z i hz hz' => (box_steps X hg hc hM s o hgood hfar z i hz hz').le) (X.T'.proj Y)
  have hd : X.T'.dist o (X.T'.proj Y) ≤ 1 + X.g.centreDist z Y / X.g.side := by
    rw [← ho]
    exact (ObsTorus.dist_sub_le X.T' _ _).trans (centre_index_bound hg z Y)
  have hstep := DriftHighPrediction.stepNorm_le_two_eucl (shortOffset X.T' o (X.T'.proj Y))
  rw [shortOffset_norm] at hstep
  have hr : 0 ≤ X.g.centreDist z Y / X.g.side := div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
  have hex := exp_moment hc' hr
  change ‖((extendedState X s o).V (X.T'.proj Y) : Amb n) - s.V o‖ ≤ _
  calc
    _ ≤ (stepNorm (shortOffset X.T' o (X.T'.proj Y)) : ℝ) * (4 * X.u') := h
    _ ≤ (2 * (1 + X.g.centreDist z Y / X.g.side)) * (8 * X.u) := by
      exact mul_le_mul (by linarith [hd, hstep]) (by linarith)
        (by positivity) (by linarith)
    _ ≤ _ := by
      have ha := mul_le_mul_of_nonneg_right hex hu.le
      nlinarith

private theorem local_bounds {A : ℕ → ℝ} {F : FormClass} {κ : Lattice → ℝ}
    {C : Lattice → Lattice → ℝ} (hg : X.g.IsRegular A) (hκ : IsForm F κ)
    (hC : X.g.IsCovariance κ C) (hpred : X.O.pred = X.g.pred C) (havg : X.O.avg = X.g.avg)
    (hc : X.T.IsCoarse X.g X.T') {c B ρ : ℝ} (hc' : 0 < c) (hB' : 0 < B)
    (hK : ∀ ds : List (Fin 2), ds.length ≤ 3 →
      KernelLe (fun x Y => X.g.centreDist x Y / X.g.side) c
        (fun x Y => latticeDiff ds (fun x => X.g.pred C x Y) x)
        (B / (X.g.side : ℝ) ^ ds.length) (B * (X.g.side : ℝ) ^ (2 - (ds.length : ℤ))))
    (h1 : ∀ x, HasSum (X.g.pred C x) 1)
    (hM : 1000 * (X.g.side : ℝ) ≤ X.M) (hM' : 1000 ≤ (X.M : ℝ))
    (hu : 0 < X.u) (hu' : X.u' ≤ 2 * X.u) (hu'₀ : 0 < X.u')
    (hT : X.T'.Long (2 * (2 * (X.M : ℝ) / X.g.side + 5)))
    (hρ : (X.g.side : ℝ) * ρ ≤ X.u) (hρ₀ : 0 ≤ ρ)
    (hsmall : (16 * (1 + c⁻¹) * B + 3) * X.u ≤ 1)
    (hcompare : ∀ (t : StepState n G G') (Y : G'),
      wide X.g X.T' X.M 1 {Y} ⊆ t.B → X.IsGood t (wide X.g X.T' X.M 1 {Y}) →
      ¬ X.Near t.m 4 (X.g.blockPlace (X.T'.lift Y)) →
      ∀ x ∈ X.sites {Y}, ‖(X.predicted t x : Amb n) -
        ∑' Z, X.ker.pred x Z • (t.V Z : Amb n)‖ ≤ ρ)
    (s : StepState n G G') (o : G') (hsB : wide X.g X.T' X.M 1 {o} ⊆ s.B)
    (hgood : X.IsGood s (wide X.g X.T' X.M 1 {o}))
    (hfar : ¬ X.Near s.m 4 (X.g.blockPlace (X.T'.lift o))) :
    let D := 16 * (1 + c⁻¹) * B + 3
    (∀ x ∈ X.sites {o}, ‖X.mu s x‖ ≤ D * X.u ∧ ∀ μ, X.g.side *
      ‖(X.predicted s (X.T.tip (x, μ)) : Amb n) - X.predicted s x‖ ≤ D * X.u) ∧
    ‖(s.V o : Amb n) - X.g.mean (fun k =>
      (X.predicted s (X.T.siteOf X.g X.T' o k) : Amb n))‖ ≤ D * X.u := by
  classical
  let D := 16 * (1 + c⁻¹) * B + 3
  let t := extendedState X s o
  have hside : (1 : ℝ) ≤ X.g.side := by exact_mod_cast hg.lawful.side_pos
  have hρ' : ρ ≤ X.u :=
    (le_mul_of_one_le_left hρ₀ hside).trans hρ
  have hgood' := extended_good X hg.lawful hc hM hu'₀ hT s o hgood hfar
  have hagree := extended_agreement X hg.lawful hc hM s o hsB hfar
  have hrange : (X.range : ℝ) ≤ X.M / 100000 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 100000)).2
    exact_mod_cast Nat.div_mul_le_self X.M (10 ^ 5)
  have hcut : (cutRange X.M : ℝ) ≤ X.M / 100000 := by
    exact (by exact_mod_cast Nat.div_le_self (X.M / 10 ^ 5) 10 :
      (cutRange X.M : ℝ) ≤ X.range).trans hrange
  have hlocal (y : G) (hy : X.T.placeDist (X.T.sitePlace y)
      (X.g.blockPlace (X.T'.lift o)) ≤ X.g.side + 1) :
      X.mu s y = X.mu t y ∧ X.predicted s y = X.predicted t y := by
    apply centre_agreement hg hc havg hagree y
    unfold reach
    linarith
  have hvalue (y : G) (hy : X.T'.dist o (X.T.blockOf X.g X.T' y) ≤ 1) :
      ‖(X.predicted t y : Amb n) - ∑' Z, X.ker.pred y Z • (t.V Z : Amb n)‖ ≤ ρ := by
    let Y := X.T.blockOf X.g X.T' y
    have hsub := extended_window_subset X hg.lawful hM s o Y hy
    have hg' : X.IsGood t (wide X.g X.T' X.M 1 {Y}) := by
      intro f hf hm
      exact hgood' f (by
        simp only [Periods.bondsIn, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          and_true] at hf ⊢
        exact ⟨hsub hf.1, hsub hf.2⟩) hm
    exact hcompare t Y hsub hg' (by simp [t, extendedState, StepOn.Near, IsNear]) y
      ((mem_sites_iff X hg.lawful hc _ _).mpr (by simp [Y]))
  have habs (z : Lattice) : Summable fun Y => ‖X.g.pred C z Y‖ := by
    apply prediction_abs hc'.le (B := B) (D := B * (X.g.side : ℝ) ^ (2 : ℤ))
    simpa [latticeDiff] using hK [] (by decide)
  have hfold (z : Lattice) : (∑' Y, X.ker.pred (X.T.proj z) Y • (t.V Y : Amb n)) =
      ∑' Y, X.g.pred C z Y • (t.V (X.T'.proj Y) : Amb n) := by
    change (∑' Y, foldKernel X.T.lift X.T'.proj X.O.pred (X.T.proj z) Y • (t.V Y : Amb n)) = _
    rw [hpred]
    exact prediction_on_lift X.T X.T' hc hg hκ hC habs t.V z
  have hpoint (x : G) (hx : x ∈ X.sites {o}) :
      ‖(X.predicted s x : Amb n) - s.V o‖ ≤ (16 * (1 + c⁻¹) * B + 1) * X.u ∧
      ∀ μ, X.g.side * ‖(X.predicted s (X.T.tip (x, μ)) : Amb n) - X.predicted s x‖ ≤
        D * X.u := by
    have ho : X.T.blockOf X.g X.T' x = o := by
      simpa using (mem_sites_iff X hg.lawful hc _ _).mp hx
    have hdist := place_near_parent hg.lawful X.T X.T' hc x
    rw [ho] at hdist
    have hloc := hlocal x (by linarith)
    let z := X.T.lift x
    have hz : X.T.proj z = x := X.T.proj_lift x
    have hmom := extended_predictor_moment X hg.lawful hc hc' hM hu hu' hu'₀ s o z
      ho hgood hfar
    have hp := plane_prediction_bounds X.T' hc'.le hK h1 t.V (s.V o : Amb n) z
      (D := 16 * (1 + c⁻¹) * X.u) (by positivity) hmom
    let P := fun y => ∑' Y, X.g.pred C y Y • (t.V (X.T'.proj Y) : Amb n)
    have hv := hvalue x (by
      rw [ho]
      have h := ObsTorus.dist_sub_le X.T' (X.T'.lift o) (X.T'.lift o)
      rw [X.T'.proj_lift, sub_self, show euclNorm 0 = 0 by simp [euclNorm]] at h
      linarith)
    rw [← hz, hfold] at hv
    change ‖(X.predicted t (X.T.proj z) : Amb n) - P z‖ ≤ ρ at hv
    rw [hz] at hv
    constructor
    · rw [hloc.2]
      have hp₀ : ‖P z - (s.V o : Amb n)‖ ≤ (16 * (1 + c⁻¹) * X.u) * B := hp.1
      exact (norm_sub_le_norm_sub_add_norm_sub _ (P z) _).trans (by nlinarith)
    · intro μ
      let y := X.T.tip (x, μ)
      have hy : X.T.proj (z + unitStep μ) = y := by
        simp [y, z, Periods.tip, Periods.step, X.T.proj_lift]
      have hxy : X.T.dist y x ≤ 1 := by
        rw [ObsEnergy.dist_symm]
        exact (ObsTorus.dist_le X.T (z := unitStep μ)
          (by simp [y, Periods.tip, Periods.step])).trans
          (by rw [ObsEnergy.unit_length])
      have hdist' := place_triangle X.T (X.T.sitePlace y) (X.T.sitePlace x)
        (X.g.blockPlace (X.T'.lift o))
      rw [site_place_dist] at hdist'
      have hl := hlocal y (by linarith)
      have ht := tip_parent_distance X hg.lawful hc x μ
      rw [ho] at ht
      have hv' := hvalue y ht
      rw [← hy, hfold] at hv'
      change ‖(X.predicted t (X.T.proj (z + unitStep μ)) : Amb n) - P (z + unitStep μ)‖ ≤ ρ at hv'
      rw [hy] at hv'
      have hp' : ‖P (z + unitStep μ) - P z‖ ≤
          (16 * (1 + c⁻¹) * X.u) * (B / X.g.side) := hp.2 μ
      rw [hl.2, hloc.2]
      have htri := norm_sub_le_norm_sub_add_norm_sub (X.predicted t y : Amb n)
        (P (z + unitStep μ)) (X.predicted t x : Amb n)
      have htri' := norm_sub_le_norm_sub_add_norm_sub (P (z + unitStep μ))
        (P z) (X.predicted t x : Amb n)
      rw [norm_sub_rev (P z)] at htri'
      have hh := mul_le_mul_of_nonneg_left
        (show ‖(X.predicted t y : Amb n) - X.predicted t x‖ ≤
          2 * ρ + (16 * (1 + c⁻¹) * X.u) * (B / X.g.side) by linarith)
        (Nat.cast_nonneg (α := ℝ) X.g.side)
      have hside' : (X.g.side : ℝ) ≠ 0 := by linarith
      change (X.g.side : ℝ) * ‖(X.predicted t y : Amb n) - X.predicted t x‖ ≤
        (16 * (1 + c⁻¹) * B + 3) * X.u
      rw [mul_add, show (X.g.side : ℝ) * (16 * (1 + c⁻¹) * X.u * (B / X.g.side)) =
        16 * (1 + c⁻¹) * B * X.u by field_simp] at hh
      nlinarith only [hh, hρ, hu]
  constructor
  · intro x hx
    have ho : X.T.blockOf X.g X.T' x = o := by
      simpa using (mem_sites_iff X hg.lawful hc _ _).mp hx
    obtain ⟨hch, hdiff⟩ := hpoint x hx
    have hch' : ‖(X.predicted s x : Amb n) - X.parent s.V x‖ ≤ D * X.u := by
      rw [StepOn.parent, ho]
      exact hch.trans (by dsimp [D]; ring_nf; linarith only [hu])
    exact ⟨(mu_norm_le_of_chord X s x (by linarith [hch', hsmall])).trans hch', hdiff⟩
  · apply mean_chord_le hg
    intro k hk
    have hx : X.T.siteOf X.g X.T' o k ∈ X.sites {o} :=
      (mem_sites_iff X hg.lawful hc _ _).mpr (by rw [parent_site X hg.lawful hc o k hk]; simp)
    rw [norm_sub_rev]
    exact (hpoint _ hx).1.trans (by ring_nf; linarith only [hu])

private theorem regular_bounds {Cl : StepClass} {L k m r L₁ : ℕ}
    {σ : ℕ → ℕ → ℝ} {a W Kc P H K δ κ J c B : ℝ}
    (hData : X.toStepData.IsRegular Cl n L σ a W Kc P H k)
    (hR : X.IsRegular r K δ κ true) (hlarge : X.toStepData.IsLarge (m + 2) J)
    (hL' : 32 ≤ L) (hL₁ : L₁ ≤ L) (hK : 1 ≤ K)
    (hc : 0 < c) (hB : 0 < B) (hJ : 1 ≤ J)
    (hJ₀ : 1000 * (5 * (L : ℝ)) ≤ J) (hJ₁ : 4 * (5 * (L : ℝ)) * K ≤ J)
    (hJ₂ : 2 * (16 * (1 + c⁻¹) * B + 3) + 1 ≤ J)
    (hPred : ∀ g : StepGrid, g.IsRegular Cl.A → L₁ ≤ g.side →
      ∀ (κ : Lattice → ℝ) (C : Lattice → Lattice → ℝ), IsForm Cl.F κ →
      g.IsCovariance κ C →
      (∀ ds : List (Fin 2), ds.length ≤ 3 →
        KernelLe (fun x Y => g.centreDist x Y / g.side) c
          (fun x Y => latticeDiff ds (fun x => g.pred C x Y) x)
          (B / (g.side : ℝ) ^ ds.length) (B * (g.side : ℝ) ^ (2 - (ds.length : ℤ)))) ∧
      (∀ x, HasSum (g.pred C x) 1) ∧
      (∀ x μ, HasSum (fun Y => g.pred C x Y * g.centre Y μ) (x μ)))
    (hcompare : ∀ (t : StepState n G G') (Y : G'),
      wide X.g X.T' X.M 1 {Y} ⊆ t.B → X.IsGood t (wide X.g X.T' X.M 1 {Y}) →
      ¬ X.Near t.m 4 (X.g.blockPlace (X.T'.lift Y)) →
      ∀ x ∈ X.sites {Y}, ‖(X.predicted t x : Amb n) -
        ∑' Z, X.ker.pred x Z • (t.V Z : Amb n)‖ ≤
        K * X.big ^ m * (X.u ^ 2 + Real.exp (-(X.M : ℝ) / K))) :
    let D := 16 * (1 + c⁻¹) * B + 3
    ∀ (s : StepState n G G') (o : G'),
      wide X.g X.T' X.M 1 {o} ⊆ s.B → X.IsGood s (wide X.g X.T' X.M 1 {o}) →
      ¬ X.Near s.m 4 (X.g.blockPlace (X.T'.lift o)) →
      (∀ x ∈ X.sites {o}, ‖X.mu s x‖ ≤ D * X.u ∧ ∀ μ, X.g.side *
        ‖(X.predicted s (X.T.tip (x, μ)) : Amb n) - X.predicted s x‖ ≤ D * X.u) ∧
      ‖(s.V o : Amb n) - X.g.mean (fun k =>
        (X.predicted s (X.T.siteOf X.g X.T' o k) : Amb n))‖ ≤ D * X.u := by
  let D := 16 * (1 + c⁻¹) * B + 3
  have hD : 0 < D := by dsimp [D]; positivity
  let ρ := K * X.big ^ m * (X.u ^ 2 + Real.exp (-(X.M : ℝ) / K))
  obtain ⟨ε, κ₀, C, _, hReg, _⟩ := hData.kernels
  have hside : 32 ≤ X.g.side := by rcases hData.side with h | h <;> omega
  have hside' : X.g.side ≤ 5 * L := by rcases hData.side with h | h <;> omega
  have hs₀ : (32 : ℝ) ≤ X.g.side := by exact_mod_cast hside
  have hs₁ : (X.g.side : ℝ) ≤ 5 * L := by exact_mod_cast hside'
  have hM : 1000 * (X.g.side : ℝ) ≤ X.M := by linarith [hlarge.range.1]
  have hM' : 1000 ≤ (X.M : ℝ) := by linarith
  have hLreal : (32 : ℝ) ≤ L := by exact_mod_cast hL'
  have hKJ : K ≤ J := by nlinarith [hJ₁]
  have hsize : 4 * (X.g.side : ℝ) * K ≤ J := by
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs₁ (by norm_num))
      (zero_le_one.trans hK)).trans hJ₁
  have hT : X.T'.Long (2 * (2 * (X.M : ℝ) / X.g.side + 5)) := by
    intro z hz hzz
    have ht := hR.long z hz hzz
    have hm := hlarge.ratioM.2
    have hdiv : (X.M : ℝ) / X.g.side ≤ X.M / 32 :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) hs₀
    have hh := le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) X.M') hK
    rw [mul_div_assoc]
    linarith
  have hρ : (X.g.side : ℝ) * ρ ≤ X.u :=
    scale_error hlarge hJ hK hKJ (by linarith) hsize
  have hρ₀ : 0 ≤ ρ := by
    dsimp [ρ]
    have := hlarge.normal.big
    positivity
  have hsmall : D * X.u ≤ 1 := by
    have hp : X.p ≤ X.big := by
      unfold StepData.big
      linarith [Nat.cast_nonneg (α := ℝ) X.M]
    have hp' : X.p ≤ X.big ^ (m + 2) := hp.trans
      (le_self_pow₀ hlarge.normal.big (by omega : m + 2 ≠ 0))
    have he : 0 ≤ X.eps := inv_nonneg.mpr (Real.sqrt_nonneg _)
    have hs := mul_le_mul_of_nonneg_right hp' he
    have hu : X.u ≤ 2 * (X.big ^ (m + 2) * X.eps) := by
      linarith only [hlarge.window.2, hs]
    have hdu := mul_le_mul_of_nonneg_left hu hD.le
    have hju := mul_le_mul_of_nonneg_right (show 2 * D ≤ J by linarith)
      (mul_nonneg (pow_nonneg (zero_le_one.trans hlarge.normal.big) (m + 2)) he)
    nlinarith [hlarge.small]
  have hside₁ : L₁ ≤ X.g.side := by rcases hData.side with h | h <;> omega
  obtain ⟨hKpred, hmass, _⟩ := hPred X.g hReg.grid hside₁ κ₀ C hReg.form hReg.cov
  apply local_bounds X hReg.grid hReg.form hReg.cov hReg.step.2.1 hReg.step.2.2.1
    hR.coarse hc hB hKpred hmass hM hM' hlarge.ratioU.1 hlarge.ratioU.2.2
    (hlarge.ratioU.1.trans_le hlarge.ratioU.2.1) hT hρ hρ₀ hsmall hcompare

end SigmaModel.CentreChords

namespace SigmaModel

open CentreChords

private theorem enlarge_scales {n : ℕ} {Cl : StepClass}
    {Q Q' : ℕ → ℝ → StepData → Prop} (hn : 3 ≤ n) (hLarge : LargeStep.Stmt)
    (L₁ : ℕ) (hQ : Uniformly n Cl Q) (J : ℕ → ℝ → ℝ)
    (hJ : ∀ L K, 32 ≤ L → 1 ≤ K → 1 ≤ J L K)
    (hstep : ∀ (m L : ℕ) (K : ℝ) (X : StepData) (σ : ℕ → ℕ → ℝ)
      (a W Kc P H : ℝ) (k : ℕ), 32 ≤ L → L₁ ≤ L → 1 ≤ K →
      X.IsRegular Cl n L σ a W Kc P H k → X.IsLarge (m + 2) (J L K) →
      Q m K X → Q' m K X) : Uniformly n Cl Q' := by
  obtain ⟨m, L₀, P₀, hQ⟩ := hQ
  obtain ⟨P₁, hLarge⟩ := hLarge n (m + 2) Cl hn
  refine ⟨m, max 32 (max L₀ L₁), max P₀ P₁, fun L hL σ a => ?_⟩
  have hL₀ : L₀ ≤ L := by omega
  have hL₁ : L₁ ≤ L := by omega
  have hL' : 32 ≤ L := by omega
  obtain ⟨W₀, hW₀, hQ⟩ := hQ L hL₀ σ a
  refine ⟨W₀, hW₀, fun W hW => ?_⟩
  obtain ⟨K₀, hK₀, hQ⟩ := hQ W hW
  refine ⟨K₀, hK₀, fun Kc hKc => ?_⟩
  obtain ⟨K, hK, hQ⟩ := hQ Kc hKc
  refine ⟨K, hK, fun P hP => ?_⟩
  obtain ⟨H₀, hQ⟩ := hQ P ((le_max_left _ _).trans hP)
  obtain ⟨H₁, hLarge⟩ := hLarge P ((le_max_right _ _).trans hP) L (by omega) (J L K)
    (hJ L K hL' hK)
  refine ⟨max H₀ H₁, fun H hH k hk X hData => ?_⟩
  exact hstep m L K X σ a W Kc P H k hL' hL₁ hK hData
    (hLarge H ((le_max_right _ _).trans hH) σ a W Kc k hk X hData)
    (hQ H ((le_max_left _ _).trans hH) k hk X hData)

private theorem far_comparison_value {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G') (m : ℕ) (K : ℝ)
    (t : StepState n G G') (Y : G') (x : G)
    (h : Summable (fun Z => |X.ker.pred x Z|) ∧
      PolynomialJetAt X.T' Y 8 X.u' (fun V =>
        (X.predicted { t with V := V } x : Amb n) -
          ∑' Z, X.ker.pred x Z • (V Z : Amb n)) t.V
        (K * X.big ^ m * (X.u ^ 2 + Real.exp (-(X.M : ℝ) / K)))) :
    ‖(X.predicted t x : Amb n) - ∑' Z, X.ker.pred x Z • (t.V Z : Amb n)‖ ≤
      K * X.big ^ m * (X.u ^ 2 + Real.exp (-(X.M : ℝ) / K)) := by
  have hval := comparison_value h.2
  simpa only using hval

theorem CentreChords.proof_of (hPrediction : Prediction.Stmt) (hFar : FarPrediction.Stmt)
    (hLarge : LargeStep.Stmt) : CentreChords.Stmt := by
  intro n Cl hn hCl
  obtain ⟨c, B, L₁, hc, hB, hPred⟩ := hPrediction Cl.A Cl.F
  let D := 16 * (1 + c⁻¹) * B + 3
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D, hD, ?_⟩
  let J (L : ℕ) (K : ℝ) :=
    max (1000 * (5 * (L : ℝ))) (max (4 * (5 * (L : ℝ)) * K) (2 * D + 1))
  apply enlarge_scales hn hLarge L₁ (hFar n Cl hn hCl) J
  · intro L K _ _
    have hJ₂ : 2 * D + 1 ≤ J L K := (le_max_right _ _).trans (le_max_right _ _)
    linarith
  · intro m L K X₀ σ a W Kc P H k hL' hL₁ hK hData hlarge hF
    have hJ₀ : 1000 * (5 * (L : ℝ)) ≤ J L K := le_max_left _ _
    have hJ₁ : 4 * (5 * (L : ℝ)) * K ≤ J L K :=
      (le_max_left _ _).trans (le_max_right _ _)
    have hJ₂ : 2 * D + 1 ≤ J L K := (le_max_right _ _).trans (le_max_right _ _)
    have hJ : 1 ≤ J L K := by linarith
    intro 𝕜 _ G G' _ _ X r δ κ hX hR
    subst X₀
    apply regular_bounds X hData hR hlarge hL' hL₁ hK hc hB hJ hJ₀ hJ₁ hJ₂ hPred
    intro t Y ht hg hf x hx
    apply far_comparison_value X m K t Y x
    exact hF 𝕜 G G' X r δ κ rfl hR t Y ht hg hf x hx

end SigmaModel
