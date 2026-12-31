module

public import SigmaModel.Proofs.Point.WaveMoved.Rotation
public import SigmaModel.Proofs.Point.WaveMoved.Frame
public import SigmaModel.Proofs.Point.WaveMoved.Density
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Rotation and multiplication on the smooth cylinder core (L7429–L7435). -/

public section

open scoped InnerProductSpace

namespace SigmaModel.WaveMoved

open Bg

noncomputable section

variable {ι : Type*} {n : ℕ}

/-- The ambient value of a local smooth test. -/
def ambientEval (F : LocalFun ι n) (u : ι → Amb n) : ℂ :=
  F.toFun (fun x => u x)

open Classical in
/-- A line varying one ambient spin coordinate. -/
def ambientLine (u : ι → Amb n) (x : ι) (v : Amb n) (s : ℝ) : ι → Amb n :=
  fun j => u j + if j = x then s • v else 0

/-- Directional differentiation of the cylinder uses the finite coordinate projection. -/
theorem hasDerivAt_ambientEval (F : LocalFun ι n) (q : Config ι n)
    (x : ι) (i : Fin n) :
    HasDerivAt (fun s => ambientEval F (ambientLine (ambientConfig q) x
      (EuclideanSpace.single i 1) s)) (F.ambGrad q x i) 0 := by
  classical
  let a : F.sites → Amb n := fun j => q j
  by_cases hx : x ∈ F.sites
  · let v : F.sites → Amb n := Pi.single ⟨x, hx⟩ (EuclideanSpace.single i 1)
    have he (s : ℝ) : (fun j : F.sites =>
        ambientLine (ambientConfig q) x (EuclideanSpace.single i 1) s j) = a + s • v := by
      funext j
      by_cases hj : (j : ι) = x
      · have h : j = ⟨x, hx⟩ := Subtype.ext hj
        subst j
        simp [ambientLine, ambientConfig, a, v]
      · have h : j ≠ ⟨x, hx⟩ := fun h => hj (congrArg Subtype.val h)
        simp [ambientLine, ambientConfig, a, v, hj, h]
    have hd := ((hasDerivAt_const (0 : ℝ) a).add
      ((hasDerivAt_id 0).smul_const v))
    have hd' : HasDerivAt (fun s : ℝ => a + s • v) v 0 := by
      convert hd using 1
      · rfl
      · simp
    have hf : HasFDerivAt F.toFun (fderiv ℝ F.toFun a) (a + (0 : ℝ) • v) := by
      simpa only [zero_smul, add_zero] using
        (F.smooth.differentiable (by simp) a).hasFDerivAt
    have h' : HasDerivAt (fun s : ℝ => F.toFun (a + s • v))
        (fderiv ℝ F.toFun a v) 0 := hf.comp_hasDerivAt 0 hd'
    simpa only [ambientEval, he, LocalFun.ambGrad, hx, dite_true, a, v] using h'
  · have he (s : ℝ) : (fun j : F.sites =>
        ambientLine (ambientConfig q) x (EuclideanSpace.single i 1) s j) = a := by
      funext j
      have hj : (j : ι) ≠ x := fun h => hx (h ▸ j.property)
      simp [ambientLine, ambientConfig, a, hj]
    simpa only [ambientEval, he, LocalFun.ambGrad, hx, dite_false] using
      (hasDerivAt_const (0 : ℝ) (F.toFun a))

/-- Ambient evaluation agrees with the cylinder's value on the spheres. -/
theorem ambientEval_val (F : LocalFun ι n) (q : Config ι n) :
    ambientEval F (ambientConfig q) = F.val q := by
  unfold ambientEval ambientConfig LocalFun.val
  rfl

open Classical in
def ambientTurn (y : ι) (g : Amb n ≃ₗᵢ[ℝ] Amb n) (u : ι → Amb n) : ι → Amb n :=
  fun x => if x = y then g (u x) else u x

theorem ambientTurn_config (y : ι) (g : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config ι n) :
    ambientTurn y g (ambientConfig q) = ambientConfig (turn y g q) := by
  funext x
  by_cases hx : x = y <;> simp [ambientTurn, ambientConfig, turn, hx, rotSpin]

private theorem ambientTurn_line (y : ι) (g : Amb n ≃ₗᵢ[ℝ] Amb n) (u : ι → Amb n)
    {x : ι} (hx : x ≠ y) (v : Amb n) (s : ℝ) :
    ambientTurn y g (ambientLine u x v s) = ambientLine (ambientTurn y g u) x v s := by
  funext j
  by_cases hj : j = y
  · subst j
    simp [ambientTurn, ambientLine, Ne.symm hx]
  · simp [ambientTurn, ambientLine, hj]

open Classical in
/-- Rotating a spin in a smooth cylinder preserves the cylinder support. -/
def turnTest (F : LocalFun ι n) (y : ι) (g : Amb n ≃ₗᵢ[ℝ] Amb n) : LocalFun ι n :=
  let L : (F.sites → Amb n) →L[ℝ] (F.sites → Amb n) :=
    ContinuousLinearMap.pi fun j =>
      (if (j : ι) = y then g.toContinuousLinearMap else ContinuousLinearMap.id ℝ _).comp
        (ContinuousLinearMap.proj j)
  ⟨F.sites, F.toFun ∘ L, F.smooth.comp L.contDiff⟩

theorem turnTest_ambient (F : LocalFun ι n) (y : ι) (g : Amb n ≃ₗᵢ[ℝ] Amb n)
    (u : ι → Amb n) : ambientEval (turnTest F y g) u = ambientEval F (ambientTurn y g u) := by
  unfold ambientEval turnTest
  dsimp only [Function.comp_apply]
  apply congrArg F.toFun
  funext j
  by_cases hj : (j : ι) = y <;> simp [ambientTurn, hj]

theorem turnTest_val (F : LocalFun ι n) (y : ι) (g : Amb n ≃ₗᵢ[ℝ] Amb n)
    (q : Config ι n) : (turnTest F y g).val q = F.val (turn y g q) := by
  rw [← ambientEval_val, turnTest_ambient, ambientTurn_config, ambientEval_val]

theorem turnTest_grad (F : LocalFun ι n) (y : ι) (g : Amb n ≃ₗᵢ[ℝ] Amb n)
    (q : Config ι n) {x : ι} (hx : x ≠ y) :
    (turnTest F y g).grad q x = F.grad (turn y g q) x := by
  have ha (i : Fin n) : (turnTest F y g).ambGrad q x i =
      F.ambGrad (turn y g q) x i := by
    have h := hasDerivAt_ambientEval (turnTest F y g) q x i
    simp only [turnTest_ambient, ambientTurn_line y g _ hx, ambientTurn_config] at h
    exact h.unique (hasDerivAt_ambientEval F (turn y g q) x i)
  ext i
  simp only [LocalFun.grad, WithLp.ofLp_toLp, ha, turn_off g q hx]


/-- A product of cylinder tests is again a cylinder on their union. -/
def mulTest (F G : LocalFun ι n) : LocalFun ι n := by
  classical
  let S := F.sites ∪ G.sites
  let L : (S → Amb n) →L[ℝ] (F.sites → Amb n) :=
    ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj
      ⟨j, Finset.mem_union_left _ j.property⟩
  let M : (S → Amb n) →L[ℝ] (G.sites → Amb n) :=
    ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj
      ⟨j, Finset.mem_union_right _ j.property⟩
  exact ⟨S, fun u => F.toFun (L u) * G.toFun (M u),
    (F.smooth.comp L.contDiff).mul (G.smooth.comp M.contDiff)⟩

theorem mulTest_ambient (F G : LocalFun ι n) (u : ι → Amb n) :
    ambientEval (mulTest F G) u = ambientEval F u * ambientEval G u := by
  unfold ambientEval mulTest
  rfl

theorem mulTest_val (F G : LocalFun ι n) (q : Config ι n) :
    (mulTest F G).val q = F.val q * G.val q := by
  rw [← ambientEval_val, mulTest_ambient, ambientEval_val, ambientEval_val]

theorem mulTest_grad (F G : LocalFun ι n) (q : Config ι n) (x : ι) :
    (mulTest F G).grad q x = F.val q • G.grad q x + G.val q • F.grad q x := by
  have ha (i : Fin n) : (mulTest F G).ambGrad q x i =
      F.ambGrad q x i * G.val q + F.val q * G.ambGrad q x i := by
    have h := hasDerivAt_ambientEval (mulTest F G) q x i
    simp only [mulTest_ambient] at h
    have hd := (hasDerivAt_ambientEval F q x i).mul (hasDerivAt_ambientEval G q x i)
    have he : ambientLine (ambientConfig q) x (EuclideanSpace.single i 1) 0 =
        ambientConfig q := by
      funext j
      simp [ambientLine]
    rw [he, ambientEval_val, ambientEval_val] at hd
    exact h.unique hd
  have hF : (∑ j, (↑((q x : Amb n) j) : ℂ) * (F.ambGrad q x j * G.val q)) =
      G.val q * ∑ j, (↑((q x : Amb n) j) : ℂ) * F.ambGrad q x j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hG : (∑ j, (↑((q x : Amb n) j) : ℂ) * (F.val q * G.ambGrad q x j)) =
      F.val q * ∑ j, (↑((q x : Amb n) j) : ℂ) * G.ambGrad q x j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  ext i
  simp only [LocalFun.grad, WithLp.ofLp_toLp, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    ha, mul_add, Finset.sum_add_distrib, hF, hG]
  ring


variable {t w : ℕ}

local notation "Ω" => Config (Site t w) n

/-- Number of oriented bonds from one endpoint to another. -/
@[expose] def incidentCount (y x : Site t w) : ℝ :=
  ∑ k : Fin 2 × Bool, if neighbour y k = x then 1 else 0

/-- Smooth local cylinder representing the density ratio of a one-site spin turn. -/
def densityTest (β : ℝ) (y : Site t w) (g : Amb n ≃ₗᵢ[ℝ] Amb n) :
    LocalFun (Site t w) n := by
  classical
  let S := insert y (Finset.univ.image (fun k => neighbour y k))
  let yc : S := ⟨y, Finset.mem_insert_self _ _⟩
  let j (k : Fin 2 × Bool) : S :=
    ⟨neighbour y k, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  let U (u : S → Amb n) := β * ∑ k, inner ℝ (u (j k)) (g.symm (u yc) - u yc)
  exact ⟨S, fun u => (Real.exp (U u) : ℂ), by
    have hU : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) U := by
      unfold U
      apply contDiff_const.mul
      apply ContDiff.sum
      intro k _
      exact (contDiff_apply ℝ (Amb n) (j k)).inner ℝ
        ((g.symm.toContinuousLinearMap.contDiff.comp (contDiff_apply ℝ (Amb n) yc)).sub
          (contDiff_apply ℝ (Amb n) yc))
    exact Complex.ofRealCLM.contDiff.comp hU.exp⟩

theorem densityTest_ambient (β : ℝ) (y : Site t w) (g : Amb n ≃ₗᵢ[ℝ] Amb n)
    (u : Site t w → Amb n) :
    ambientEval (densityTest β y g) u =
      (Real.exp (β * ∑ k : Fin 2 × Bool, inner ℝ (u (neighbour y k))
        (g.symm (u y) - u y)) : ℂ) := by
  unfold ambientEval densityTest
  rfl

theorem densityTest_val (β : ℝ) (y : Site t w) (g : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Ω) :
    (densityTest β y g).val q = (Real.exp (logRatio β y g q) : ℂ) := by
  rw [← ambientEval_val, densityTest_ambient]
  rfl

private theorem densityTest_ambGrad (β : ℝ) (y : Site t w) (g : Amb n ≃ₗᵢ[ℝ] Amb n)
    (q : Ω) {x : Site t w} (hx : x ≠ y) (i : Fin n) :
    (densityTest β y g).ambGrad q x i =
      ((Real.exp (logRatio β y g q) * β * incidentCount y x *
        (g.symm (q y : Amb n) - (q y : Amb n)) i : ℝ) : ℂ) := by
  let d := g.symm (q y : Amb n) - (q y : Amb n)
  let K := β * incidentCount y x * d i
  have he (s : ℝ) : ambientEval (densityTest β y g)
      (ambientLine (ambientConfig q) x (EuclideanSpace.single i 1) s) =
      (Real.exp (logRatio β y g q + s * K) : ℂ) := by
    rw [densityTest_ambient]
    congr 2
    have hy : ambientLine (ambientConfig q) x (EuclideanSpace.single i 1) s y =
        (q y : Amb n) := by simp [ambientLine, Ne.symm hx, ambientConfig]
    rw [hy]
    change β * ∑ k : Fin 2 × Bool, inner ℝ
        (ambientLine (ambientConfig q) x (EuclideanSpace.single i 1) s (neighbour y k)) d =
      logRatio β y g q + s * K
    have hk (k : Fin 2 × Bool) : inner ℝ
        (ambientLine (ambientConfig q) x (EuclideanSpace.single i 1) s (neighbour y k)) d =
        inner ℝ (q (neighbour y k) : Amb n) d +
          (if neighbour y k = x then 1 else 0) * (s * d i) := by
      by_cases h : neighbour y k = x <;>
        simp [ambientLine, h, ambientConfig, inner_add_left, real_inner_smul_left,
          EuclideanSpace.inner_single_left]
    simp only [hk, logRatio, d, Finset.sum_add_distrib, ← Finset.sum_mul, K, incidentCount]
    ring
  have h := hasDerivAt_ambientEval (densityTest β y g) q x i
  simp only [he] at h
  have h₀ : HasDerivAt (fun s : ℝ => Real.exp (logRatio β y g q + s * K))
      (Real.exp (logRatio β y g q) * K) 0 := by
    convert ((hasDerivAt_const (0 : ℝ) (logRatio β y g q)).add
      ((hasDerivAt_id 0).mul_const K)).exp using 1 <;> simp
  have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h₀
  have hh := h.unique hc
  simpa [K, d, mul_assoc] using hh

/-- Exterior-spin density derivative in one interior spin. -/
theorem densityTest_grad (β : ℝ) (y : Site t w) (g : Amb n ≃ₗᵢ[ℝ] Amb n)
    (q : Ω) {x : Site t w} (hx : x ≠ y) (i : Fin n) :
    (densityTest β y g).grad q x i =
      ((Real.exp (logRatio β y g q) * β * incidentCount y x *
        spinProj (q x) (g.symm (q y : Amb n) - (q y : Amb n)) i : ℝ) : ℂ) := by
  let d := g.symm (q y : Amb n) - (q y : Amb n)
  let c := Real.exp (logRatio β y g q) * β * incidentCount y x
  have hi : inner ℝ (q x : Amb n) d = ∑ j, (q x : Amb n) j * d j := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp only [LocalFun.grad, WithLp.ofLp_toLp, densityTest_ambGrad β y g q hx]
  change (↑(c * d i) : ℂ) - (↑((q x : Amb n) i) : ℂ) *
    ∑ j, (↑((q x : Amb n) j) : ℂ) * (↑(c * d j) : ℂ) =
      (↑(c * spinProj (q x) d i) : ℂ)
  simp only [spinProj, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hi]
  push_cast
  have he : (∑ j, (↑((q x : Amb n) j) : ℂ) * ((c : ℂ) * ↑(d j))) =
      (c : ℂ) * ∑ j, (↑((q x : Amb n) j) : ℂ) * ↑(d j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he]
  ring

end

end SigmaModel.WaveMoved
