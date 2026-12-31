module

public import SigmaModel.Proofs.Loc.PinLower.Kinetic
public import SigmaModel.Proofs.Loc.PinLower.Polynomial
public import SigmaModel.Proofs.Loc.Rough.Budgets
public import SigmaModel.Proofs.Tools.Chain.Setup
public import SigmaModel.Proofs.Loc.History.Density
public import SigmaModel.Proofs.Obs.Law.BlockKernel
public import SigmaModel.Proofs.Count.RunMass.ObservedMass
public import SigmaModel.Proofs.Lift.OffsetZeros.Action
public import SigmaModel.Proofs.Reflection.Periods.Gibbs
public import SigmaModel.Statements.Loc.PinnedPressure
public import SigmaModel.Proofs.Loc.PinLower.Scales
import all SigmaModel.Proofs.Loc.PinLower.Scales

/-! Pointwise lower density on a short configuration, and conservation of its mass,
for LocPinLower, L3157–L3159. -/

public section

open MeasureTheory Finset

namespace SigmaModel.LocPin

open DriftTorus

theorem observed_mass {n : ℕ} (hn : 3 ≤ n) (X : TorusChain)
    (g : ℕ → StepGrid) (A : ℕ → ℝ) (β : ℝ) (b : ℕ → ℝ) (i : ℕ)
    (hc : X.IsCompatible g i) (hr : ∀ k < i, (g k).IsRegular A ∧ 0 < b k) :
    let f := X.observed (n := n) g b (X.gibbs β) i
    Continuous f ∧ (∀ q, 0 ≤ f q) ∧
      (∀ r q, f (rotConfig r q) = f q) ∧
      (∫ q, f q ∂productUnif (X.Grp i) n) = periodPartition (X.per 0).proj n β := by
  intro f
  have hZ := PeriodNormalisation.proof n (by omega) β (X.per 0).proj
  have hmass := CountRunMass.observed_real_mass (by omega : 2 ≤ n) X g A b i hc hr
    (X.gibbs (n := n) β) hZ.1 (fun _ => Real.exp_pos _ |>.le) hZ.2.1 i le_rfl
  obtain ⟨hcont, _⟩ := LocHistoryProof.density_regularity (n := n) X g b β
    BlockKernel.proof A (by omega : 2 ≤ n) hr i le_rfl
  have he : f = fun q => X.locDensity g b β i q * periodPartition (X.per 0).proj n β := by
    funext q
    unfold f TorusChain.locDensity
    rw [div_mul_cancel₀ _ hZ.2.1.ne']
  refine ⟨?_, hmass.2.1, X.observed_gibbs_rotate g b β i, hmass.2.2⟩
  rw [he]
  exact hcont.mul_const _

theorem regular_short_lower {n L : ℕ} [NeZero L] {G : Type} [AddCommGroup G] [Fintype G]
    (T : Periods G) {φ : ℝ → ℝ} {C : ℝ} (K : StepRules) (hv : K.geom.IsValid φ L C)
    {σ : ℕ → ℕ → ℝ} {i : ℕ} (hp : CoefBound (K.poly i) σ C)
    {κ : Lattice → ℝ} {rate B : ℝ}
    (hr : EdgeCoef.IsRoot (fun z μ ν => K.geom.edge i (toPlane z) μ ν) κ K.geom.c₀ rate B)
    {b u δ ω v w : ℝ} {M : ℕ} {Y : BulkPart ℝ n} {f : Config G n → ℝ}
    (hb : 0 < b) (hu : 0 < u) (hv0 : 0 ≤ v) (hvu : v ≤ u)
    (hD : T.IsRegularDensity K.geom i K.sym b (K.poly i) Y 8 M u 64 δ ω w f)
    (q : Config G n) (hq : ∀ e : EdgeOf G, ‖T.diff q e‖ ≤ v) :
    Real.exp (Y.vol * Fintype.card G -
      b * kineticGram (foldKernel T.lift T.proj (convKer κ)) (spinGram q) -
      (C * Fintype.card G *
        ∑ p ∈ polyOrders, b ^ ((p.2 : ℤ) - p.1) * (4 * v ^ 2) ^ p.2 +
        Fintype.card G * δ)) ≤ f q := by
  classical
  obtain ⟨F, V, hF, _, _, hd⟩ := hD
  have hqs (e : EdgeOf G) := (hq e).trans hvu
  rw [hd.2 q]
  unfold Periods.densityForm
  rw [DriftFiniteSide.coverSum_eq_one_of_short T V u q hqs, mul_one,
    RCLike.ofReal_real_eq_id, id_eq, ← Real.exp_eq_exp_ℝ, ← Real.exp_add]
  have hkin := short_energy_matrix T hv hr hu.le q hqs
  rw [hkin]
  apply Real.exp_le_exp.mpr
  have hpol := le_abs_self _ |>.trans (short_poly_bound T K.sym hp hb hv0 hvu q hq)
  have hsm := le_abs_self _ |>.trans (LocRough.smooth_abs_le T hF hu q)
  linarith

/-- Common coefficient of the nonkinetic error on the chosen tangent box. -/
@[expose] noncomputable def pinError (n : ℕ) (C : ℝ) : ℝ :=
  C * (104 * (4 * (n : ℝ)) ^ 4 + 8 * (4 * (n : ℝ)) ^ 2) + 4

theorem pinError_pos (n : ℕ) {C : ℝ} (hC : 0 ≤ C) : 0 < pinError n C := by
  unfold pinError
  positivity

theorem observed_short_lower {n L : ℕ} [NeZero L] {φ : ℝ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (K : StepRules) (hv : K.geom.IsValid φ L C) (hc : K.geom.c₀ ≤ 1)
    {σ : ℕ → ℕ → ℝ} (hp : ∀ i, CoefBound (K.poly i) σ C)
    (κ : ℕ → Lattice → ℝ) {rate B : ℝ} (hr : LocPressureRoots K κ rate B)
    (s : StepScales n) (β : ℝ) (b : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
    (i : ℕ) (X : TorusChain) (hb0 : b 0 = β) (hY0 : (Y 0).vol = 0)
    (ha : i = 0 ∨ K.IsAvailable s β b Y i X)
    (hb : 2 ≤ b i) (hl : 1 ≤ Real.log (b i))
    (hsmall : 4 * (n : ℝ) * boxRadius (b i) ≤ 1 / 2)
    (hu : 0 < s.u i) (hvu : 4 * (n : ℝ) * boxRadius (b i) ≤ s.u i)
    (hδ : s.δ i ≤ 4 / (b i) ^ 2)
    (o : X.Grp i) (q : Config (X.Grp i) n)
    (hq : ∀ x, ‖(q x : Amb n) - q o‖ ≤ 2 * ((n : ℝ) * boxRadius (b i))) :
    let T := X.per i
    Real.exp ((Y i).vol * Fintype.card (X.Grp i) -
      b i * kineticGram (foldKernel T.lift T.proj (convKer (κ i))) (spinGram q) -
      pinError n C * Fintype.card (X.Grp i) * (b i)⁻¹ * Real.log (b i) ^ 8) ≤
      X.observed K.grid b (X.gibbs β) i q := by
  intro T
  have hb' : 0 < b i := by linarith
  have hE : 0 ≤ pinError n C * (Fintype.card (X.Grp i) : ℝ) *
      (b i)⁻¹ * Real.log (b i) ^ 8 := by
    positivity [pinError_pos n hC]
  rcases ha with rfl | hav
  · change _ ≤ Real.exp (-periodEnergy (X.per 0).proj β q)
    rw [bare_kinetic_matrix (X.per 0) hv hc (hr 0), ← hb0, hY0, zero_mul, zero_sub]
    exact Real.exp_le_exp.mpr (sub_le_self _ hE)
  · let v := 4 * (n : ℝ) * boxRadius (b i)
    have hv0 : 0 ≤ v := by dsimp [v, boxRadius]; positivity
    have hchord (e : EdgeOf (X.Grp i)) : ‖T.diff q e‖ ≤ v := by
      rw [Periods.diff, ← sub_sub_sub_cancel_right (q (T.tip e) : Amb n) (q e.1 : Amb n)
        (q o : Amb n)]
      exact (norm_sub_le _ _).trans (by dsimp [v]; linarith [hq (T.tip e), hq e.1])
    have hd := hav i le_rfl 0 (fun z _ _ => ObsTorus.euclNorm_nonneg z)
    have hpnt := regular_short_lower T K hv (hp i) (hr i) hb' hu hv0 hvu hd q hchord
    have hpoly := pin_poly_bound hb hl (hsmall.trans (by norm_num : (1/2 : ℝ) ≤ 1))
    let a : ℝ := Fintype.card (X.Grp i)
    have hdel : s.δ i ≤ 4 * (b i)⁻¹ * Real.log (b i) ^ 8 := by
      apply hδ.trans
      have h1 : (b i)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have h2 : 0 ≤ (b i)⁻¹ := inv_nonneg.mpr hb'.le
      have hh := mul_le_mul h1 (one_le_pow₀ hl (n := 8)) (by norm_num) (by positivity)
      calc
        _ = 4 * (b i)⁻¹ * (b i)⁻¹ := by field_simp
        _ ≤ 4 * (b i)⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left (one_le_pow₀ hl) (by positivity)
    have hpol := mul_le_mul_of_nonneg_left hpoly (show 0 ≤ C * a by positivity)
    have hsm := mul_le_mul_of_nonneg_left hdel (show 0 ≤ a by positivity)
    apply le_trans (Real.exp_le_exp.mpr ?_) hpnt
    unfold pinError
    dsimp only [v, a] at hpol hsm ⊢
    linarith

end SigmaModel.LocPin
