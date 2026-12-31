module

public import SigmaModel.Statements.Grad.Weights
public import SigmaModel.Proofs.Obs.Energy.PrecisionKernel
public import SigmaModel.Proofs.Obs.Trace.RowMass
public import SigmaModel.Proofs.Obs.Trace.Star
public import SigmaModel.Proofs.Lift.BandFine.Geometry
public import SigmaModel.Proofs.Pred.Distance.PredictionRows
public import SigmaModel.Proofs.Pred.Matrices.ColumnSum
public import SigmaModel.Proofs.Pred.FinitePrecision.EqualGrid
public import SigmaModel.Proofs.Tools.Kernels.BlockColumns
public import SigmaModel.Proofs.Spin.Planar.Algebra

/-! Reference weight transport on the plane, P2:L3230–3238. -/

public section

namespace SigmaModel.GradReferenceWeights

open Compact Grad SigmaModel.Pred SigmaModel.Pred.Distance ObsFold ObsLoads
open scoped Matrix

noncomputable section

abbrev latticeDistance (x y : Lattice) : ℝ := stepNorm (x - y)

abbrev blockDistance (g : Grid) (x Y : Lattice) : ℝ := latticeDistance (g.liftIndex x) Y

theorem latticeDistance_comm (x y : Lattice) : latticeDistance x y = latticeDistance y x := by
  exact_mod_cast (show stepNorm (x-y) = stepNorm (y-x) by rw [← neg_sub y x, stepNorm_neg])

theorem latticeDistance_triangle (x y z : Lattice) :
    latticeDistance x z ≤ latticeDistance x y + latticeDistance y z := by
  exact_mod_cast (show stepNorm (x-z) ≤ stepNorm (x-y) + stepNorm (y-z) by
    simpa only [sub_add_sub_cancel] using stepNorm_add_le (x-y) (y-z))

theorem latticeDistance_nonneg (x y : Lattice) : 0 ≤ latticeDistance x y := by positivity

theorem block_shift {g : Grid} (hg : g.Legal) (hr : g.remainder = 0)
    (x z : Lattice) : g.liftIndex (x + g.L • z) = g.liftIndex x + z := by
  rw [PredFinite.liftIndex_eq (fun _ => 1) g hg hr, PredFinite.liftIndex_eq (fun _ => 1) g hg hr]
  have hp : 0 < g.L := by have := hg.2.1; omega
  have hm : (ordinaryGrid (fun _ => 1) g.L).mat *ᵥ z = g.L • z :=
    LiftBandFine.ordinary_mat _ _ _
  rw [← hm, (ordinaryGrid_isLawful _ hp).index_add]

theorem column_bound {g : Grid} (hg : g.Legal) (hr : g.remainder = 0)
    {P : Lattice → Lattice → ℝ} {a M : ℝ}
    (hc : ∀ x Y z, P (x + g.L • z) (Y + z) = P x Y)
    (hP : ∀ x, Summable (fun Y => Real.exp (a * blockDistance g x Y) * ‖P x Y‖) ∧
      (∑' Y, Real.exp (a * blockDistance g x Y) * ‖P x Y‖) ≤ M) :
    KernelLe (blockDistance g) a P M ((g.L : ℝ)^2 * M) := by
  have hp : 0 < g.L := by have := hg.2.1; omega
  let φ : ℝ → ℝ := fun _ => 1
  apply Tools.ordinary_kernelLe_of_covariant_row_sums
    (T := Periods.plane) (T' := Periods.plane)
    (ordinaryGrid_isLawful φ hp) (DriftHighPrediction.plane_coarse φ g.L)
  · intro x Y z
    change Real.exp (a * blockDistance g (x + (ordinaryGrid φ g.L).mat *ᵥ z) (Y+z)) *
      ‖P (x + (ordinaryGrid φ g.L).mat *ᵥ z) (Y+z)‖ = _
    rw [LiftBandFine.ordinary_mat, hc, show blockDistance g (x + g.L • z) (Y+z) =
      blockDistance g x Y by simp only [blockDistance, latticeDistance, block_shift hg hr,
        add_sub_add_right_eq_sub]]
  · exact hP

theorem symmetric_bound {K : Lattice → Lattice → ℝ} {a M : ℝ}
    (hs : ∀ x y, K x y = K y x)
    (h : ∀ x, Summable (fun y => Real.exp (a * latticeDistance x y) * ‖K x y‖) ∧
      (∑' y, Real.exp (a * latticeDistance x y) * ‖K x y‖) ≤ M) :
    KernelLe latticeDistance a K M M := by
  refine ⟨h, fun y => ?_⟩
  simpa only [latticeDistance_comm y, hs y] using h y

theorem identity_bound (a : ℝ) : KernelLe latticeDistance a kerOne 1 1 := by
  classical
  apply symmetric_bound (fun x y => by simp [kerOne, eq_comm])
  intro x
  have he (y : Lattice) : Real.exp (a * latticeDistance x y) * ‖kerOne x y‖ = kerOne x y := by
    by_cases h : x = y
    · subst y
      simp [kerOne, stepNorm_zero]
    · simp [kerOne, h]
  simpa only [he, (ObsTrace.delta_mass x).tsum_eq] using
    And.intro (ObsTrace.delta_mass x).summable (le_refl (1 : ℝ))

theorem product_covariant {K J : Lattice → Lattice → ℝ} {u v w : Lattice → Lattice}
    (hK : ∀ x y z, K (x + u z) (y + v z) = K x y)
    (hJ : ∀ y t z, J (y + v z) (t + w z) = J y t)
    (x t z : Lattice) : kerMul K J (x + u z) (t + w z) = kerMul K J x t := by
  unfold kerMul
  rw [← (Equiv.addRight (v z)).tsum_eq]
  exact tsum_congr fun y => congrArg₂ (· * ·) (hK x y z) (hJ y t z)

theorem prepend_prediction {g : Grid} {P Q : Lattice → Lattice → ℝ} {a D E : ℝ}
    (hg : g.Legal) (ha : 0 ≤ a) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hP : KernelLe (blockDistance g) a P D ((g.L : ℝ)^2 * D))
    (hQ : KernelLe (blockDistance g) a Q E ((g.L : ℝ)^2 * E)) :
    KernelLe latticeDistance a
      (fun Y Z => (g.L : ℝ)⁻¹ ^ 2 * kerMul (kerT P) Q Y Z) (D*E) (D*E) := by
  have hL : (g.L : ℝ) ≠ 0 := by exact_mod_cast (show g.L ≠ 0 by have := hg.2.1; omega)
  have h := (Bg.KernelProduct.proof Lattice Lattice Lattice ℝ
    (fun Y x => blockDistance g x Y) (blockDistance g) latticeDistance a
    (kerT P) Q ((g.L : ℝ)^2 * D) D E ((g.L : ℝ)^2 * E) ha
    (by positivity) hD hE (by positivity)
    (fun _ _ => by positivity) (fun _ _ => by positivity)
    (fun Y x Z => (latticeDistance_triangle Y (g.liftIndex x) Z).trans_eq
      (by rw [latticeDistance_comm Y (g.liftIndex x)])) ⟨hP.2, hP.1⟩ hQ).2
  have hs := ObsEnergy.kernel_scale (t := (g.L : ℝ)⁻¹ ^ 2) (by positivity) h
  have h₁ : (g.L : ℝ)⁻¹ ^ 2 * ((g.L : ℝ)^2 * D * E) = D * E := by
    field_simp
  have h₂ : (g.L : ℝ)⁻¹ ^ 2 * (D * ((g.L : ℝ)^2 * E)) = D * E := by
    field_simp
  simpa only [h₁, h₂, kerMul] using hs

/-- Plane prediction estimates used by the weight recursion. -/
structure Transport (g : Grid) (P : Lattice → Lattice → ℝ) (a D q : ℝ) : Prop where
  legal : g.Legal
  exactSide : g.remainder = 0
  covariant : ∀ x Y z, P (x + g.L • z) (Y + z) = P x Y
  rowMass : ∀ x, HasSum (P x) 1
  columnMass : ∀ Y, HasSum (fun x => P x Y) ((g.L : ℝ)^2)
  bound : KernelLe (blockDistance g) a P D ((g.L : ℝ)^2 * D)
  cancel : ∀ (z : Lattice) (f : Lattice → ℝ), HasSum f 0 →
    Summable (fun y => Real.exp (a * latticeDistance z y) * ‖f y‖) →
    Summable (fun Y => Real.exp (a * blockDistance g z Y) * ‖∑' y, f y * P y Y‖) ∧
    (∑' Y, Real.exp (a * blockDistance g z Y) * ‖∑' y, f y * P y Y‖) ≤
      q * ∑' y, Real.exp (a * latticeDistance z y) * ‖f y‖

theorem Transport.push_cancel {g : Grid} {P K : Lattice → Lattice → ℝ}
    {a D q M : ℝ} (T : Transport g P a D q)
    (ha : 0 ≤ a) (hD : 0 ≤ D) (hq : 0 ≤ q) (hM : 0 ≤ M)
    (hK : KernelLe latticeDistance a K M M)
    (hc : ∀ x y z, K (x+z) (y+z) = K x y)
    (hm : ∀ x, HasSum (K x) 0) :
    KernelLe latticeDistance a (planeWeightPush g.L P K) (D * (q*M)) (D * (q*M)) := by
  have hpa := AbsBound.of_weighted ha (fun _ _ => by positivity) T.bound
  have hka := AbsBound.of_weighted ha latticeDistance_nonneg hK
  have h₀ : ∀ x y z, K (x + g.L • z) (y + g.L • z) = K x y :=
    fun x y z => hc x y (g.L • z)
  have hQ := column_bound T.legal T.exactSide (product_covariant h₀ T.covariant)
    (M := q*M) (fun x => ⟨(T.cancel x (K x) (hm x) (hK.1 x).1).1,
      (T.cancel x (K x) (hm x) (hK.1 x).1).2.trans
        (mul_le_mul_of_nonneg_left (hK.1 x).2 hq)⟩)
  unfold planeWeightPush
  rw [kerMul_assoc hpa.transpose hka hpa]
  exact prepend_prediction T.legal ha hD (mul_nonneg hq hM) T.bound hQ

theorem Transport.push_properties {g : Grid} {P K : Lattice → Lattice → ℝ}
    {a D q M : ℝ} (T : Transport g P a D q) (ha : 0 ≤ a)
    (hK : KernelLe latticeDistance a K M M)
    (hc : ∀ x y z, K (x+z) (y+z) = K x y)
    (hs : ∀ x y, K x y = K y x)
    (hm : ∀ x, HasSum (K x) 1) :
    let W := planeWeightPush g.L P K
    (∀ x y z, W (x+z) (y+z) = W x y) ∧
    (∀ x y, W x y = W y x) ∧ ∀ x, HasSum (W x) 1 := by
  let A := kerMul (kerT P) K
  have hp := AbsBound.of_weighted ha (fun _ _ => by positivity) T.bound
  have hk := AbsBound.of_weighted ha latticeDistance_nonneg hK
  have ha' := (hp.transpose.mul hk).2
  have ht : kerT K = K := funext fun x => funext fun y => hs y x
  refine ⟨?_, ?_, ?_⟩
  · intro x y z
    unfold planeWeightPush
    have hp' : ∀ Y x z, kerT P (Y+z) (x+g.L • z) = kerT P Y x :=
      fun Y x z => T.covariant x Y z
    exact congrArg ((g.L : ℝ)⁻¹ ^ 2 * ·)
      (product_covariant (product_covariant hp' (fun x y z => hc x y (g.L • z)))
        T.covariant x y z)
  · intro x y
    have he : kerT (kerMul A P) = kerMul A P := by
      rw [SpinPlanar.kerT_mul, show kerT A = kerMul K P by
        rw [show A = kerMul (kerT P) K from rfl, SpinPlanar.kerT_mul, ht]; rfl]
      exact (kerMul_assoc hp.transpose hk hp).symm
    exact congrArg ((g.L : ℝ)⁻¹ ^ 2 * ·) (congrFun (congrFun he y) x)
  · intro x
    have h := ObsTrace.kerMul_mass hp.transpose hk hm x
    have h' := ObsTrace.kerMul_mass ha' hp T.rowMass x
    rw [h.tsum_eq] at h'
    change HasSum _ (∑' y, P y x) at h'
    rw [(T.columnMass x).tsum_eq] at h'
    have hL : (g.L : ℝ) ≠ 0 := by
      exact_mod_cast (show g.L ≠ 0 by have := T.legal.2.1; omega)
    have h'' := h'.mul_left ((g.L : ℝ)⁻¹ ^ 2)
    change HasSum (planeWeightPush g.L P K x) ((g.L : ℝ)⁻¹ ^ 2 * (g.L : ℝ)^2) at h''
    rwa [show (g.L : ℝ)⁻¹ ^ 2 * (g.L : ℝ)^2 = 1 by field_simp] at h''

theorem Transport.push_bound {g : Grid} {P K : Lattice → Lattice → ℝ}
    {a D q M : ℝ} (T : Transport g P a D q)
    (ha : 0 ≤ a) (hD : 0 ≤ D) (hq : 0 ≤ q) (hM : 0 ≤ M)
    (hK : KernelLe latticeDistance a K M M)
    (hc : ∀ x y z, K (x+z) (y+z) = K x y)
    (hm : ∀ x, HasSum (K x) 1) :
    KernelLe latticeDistance a (planeWeightPush g.L P K) (D^2 + D*(q*(M+1)))
      (D^2 + D*(q*(M+1))) := by
  let R : Lattice → Lattice → ℝ := fun x y => K x y - kerOne x y
  have hR : KernelLe latticeDistance a R (M+1) (M+1) := by
    have hneg' : KernelLe latticeDistance a (fun x y => -kerOne x y) 1 1 := by
      simpa only [Bg.KernelBound, norm_neg] using identity_bound a
    simpa only [R, sub_eq_add_neg] using ObsEnergy.kernel_add hK hneg'
  have hI (x y z : Lattice) : kerOne (x+z) (y+z) = kerOne x y := by
    classical
    simp [kerOne]
  have hr (x : Lattice) : HasSum (R x) 0 := by
    simpa only [R, sub_self] using (hm x).sub (ObsTrace.delta_mass x)
  have h := T.push_cancel ha hD hq (by positivity : 0 ≤ M+1) hR
    (fun x y z => by simp only [R, hc, hI]) hr
  have hbase := prepend_prediction T.legal ha hD hD T.bound T.bound
  have hp := AbsBound.of_weighted ha (fun _ _ => by positivity) T.bound
  have hr' := AbsBound.of_weighted ha latticeDistance_nonneg hR
  have he : kerMul (kerT P) P = kerMul (kerMul (kerT P) kerOne) P := by
    rw [kerMul_one_right]
  have hadd := ObsEnergy.kernel_add hbase h
  simp only [planeWeightPush, he] at hadd
  simp only [← mul_add] at hadd
  convert hadd using 1
  · funext x y
    have H : K = fun u v => kerOne u v + R u v := by
      funext u v
      dsimp [R]
      ring
    unfold planeWeightPush
    rw [H, kerMul_add_right hp.transpose absBound_one hr',
      kerMul_add_left (hp.transpose.mul absBound_one).2 (hp.transpose.mul hr').2 hp]
  · ring
  · ring

end
end SigmaModel.GradReferenceWeights
