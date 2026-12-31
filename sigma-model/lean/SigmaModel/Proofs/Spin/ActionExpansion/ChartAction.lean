module

public import SigmaModel.Proofs.Spin.ActionExpansion.Identity
public import SigmaModel.Proofs.Spin.ActionExpansion.KineticRead
public import SigmaModel.Proofs.Spin.ActionExpansion.PolynomialExpansion
public import SigmaModel.Proofs.Spin.ActionExpansion.PolynomialRead
public import SigmaModel.Proofs.Spin.ActionExpansion.FoldedKinetic
public import SigmaModel.Proofs.Spin.ActionExpansion.JointCoefficients

/-!
# The six chart action contributions for SpinActionExpansion

L3472–L3477 reduce at zero input after the quadratic cancellation,
the action cutoff, and the compensation of the local polynomials.
-/

@[expose] public section

open scoped Matrix RealInnerProductSpace

namespace SigmaModel.SpinActionExpansion

noncomputable section

variable {G H : Type} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H] {n : ℕ}

def kineticChart (T : Periods G) (e : Sph n) (κ : Lattice → ℝ) (σ s : ℝ)
    (z : G × Fin n → ℝ) : ℝ :=
  ∑ x, ∑ r ∈ spinActionSites σ, spinActionKernel σ κ r / 2 *
    ((gramSpin 0 1 (s • pairGram T e r x z) - 1) / s -
      inner ℝ (tangentFieldCLM e z x) (tangentFieldCLM e z (x + T.proj r)))

def kineticTail (T : Periods G) (e : Sph n) (κ : Lattice → ℝ) (σ : ℝ)
    (z : G × Fin n → ℝ) : ℝ :=
  (∑ x, ∑ y, (foldKernel T.lift T.proj (convKer (spinActionKernel σ κ)) x y -
    foldKernel T.lift T.proj (convKer κ) x y) *
    inner ℝ (tangentFieldCLM e z x) (tangentFieldCLM e z y)) / 2

def observationChart (grid : StepGrid) (T : Periods G) (U : Periods H) (e : Sph n)
    (s : ℝ) (Z : (G × Fin n) ⊕ (H × Fin n) → ℝ) : ℝ :=
  ∑ Y, (gramObservation (templateWeight grid) (.inr ())
    (s • blockGram grid T U Y e Z) / s -
    ‖(∑ x, foldKernel U.lift T.proj grid.avg Y x • jointFine e Z x) -
        jointCoarse e Z Y‖ ^ 2 / 2)

def areaChart (e : Sph n) (s : ℝ) (Z : (G × Fin n) ⊕ (H × Fin n) → ℝ) : ℝ :=
  ∑ x, Real.log (1 - s * ‖jointFine e Z x‖ ^ 2) / 2

def smoothChart (T : Periods G) (e : Sph n) (σ g : ℝ)
    (f : (spinActionPatch σ 0 → Amb n) → ℝ) (z : G × Fin n → ℝ) : ℝ :=
  spinActionFold T (spinActionTranslate f) (spinChartReadAmbient e g σ z)

def chartAction (grid : StepGrid) (T : Periods G) (U : Periods H) (e : Sph n)
    (K : StepRules) (i : ℕ) (κ : Lattice → ℝ) (σ g : ℝ)
    (f : (spinActionPatch σ 0 → Amb n) → ℝ) (Z : (G × Fin n) ⊕ (H × Fin n) → ℝ) : ℝ :=
  kineticChart T e κ σ (g ^ 2) (fineArray Z) +
    kineticTail T e κ σ (fineArray Z) +
    polynomialChart T e K i σ (g ^ 2) (fineArray Z) +
    observationChart grid T U e (g ^ 2) Z +
    areaChart e (g ^ 2) Z +
    smoothChart T e σ g f (fineArray Z)

private theorem polynomial_read_scaled (T : Periods G) (e : Sph n)
    (K : StepRules) (i : ℕ) (σ b : ℝ) (z : G × Fin n → ℝ)
    (hb : 0 < b) (hσ : 0 < σ)
    (hz : ∀ x, ‖spinChartProject e z x‖ ≤ σ ^ 20)
    (hg : ∀ x, ‖spinNoise b • spinChartProject e z x‖ ≤ 1) :
    spinActionFold T (polyPart K i σ b) (spinChartReadAmbient e (spinNoise b) σ z) =
      polynomialChart T e K i σ (spinNoise b ^ 2) z := by
  let g := spinNoise b
  rw [folded_poly_read T K i σ b g e z hσ hz hg]
  unfold polynomialChart
  refine Finset.sum_congr rfl fun p _ => ?_
  have hp : b ^ ((p.2 : ℤ) - p.1) = (g^2) ^ ((p.1 : ℤ) - p.2) := by
    rw [show g^2 = b⁻¹ from noise_sq hb, inv_zpow, ← zpow_neg]
    congr 1
    omega
  rw [hp, retainedShapes, Finset.sum_product, Finset.sum_filter]
  refine congrArg (fun x => (g^2) ^ ((p.1 : ℤ) - p.2) * x) ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  change (if templateRadius a ≤ σ^5 then _ else _) = if templateRadius a ≤ σ^5 then _ else _
  by_cases h : templateRadius a ≤ σ^5
  · simp only [h, ite_true, shapeCoef, Finset.mul_sum, mul_assoc, g]
  · simp only [h, ite_false]

private theorem observationChart_difference (grid : StepGrid) (T : Periods G)
    (U : Periods H) (e : Sph n) (b : ℝ) (hb : 0 < b)
    (z : G × Fin n → ℝ) (w : H × Fin n → ℝ) :
    let Z := Sum.elim z w
    let Z₀ := Sum.elim (0 : G × Fin n → ℝ) w
    let s := spinNoise b ^ 2
    let Q := foldKernel U.lift T.proj grid.avg
    let u := tangentFieldCLM e z
    let v := jointCoarse e Z
    b * ((∑ Y, gramObservation (templateWeight grid) (.inr ())
        (s • blockGram grid T U Y e Z)) -
        (∑ Y, gramObservation (templateWeight grid) (.inr ())
          (s • blockGram grid T U Y e (zeroInput Z)))) -
      (∑ Y, ‖(∑ x, Q Y x • u x) - v Y‖^2) / 2 +
      (∑ Y, ‖v Y‖^2) / 2 =
        observationChart grid T U e s Z - observationChart grid T U e s Z₀ := by
  intro Z Z₀ s Q u v
  have hv : jointCoarse e Z₀ = v := rfl
  have hu : jointFine e Z = u := rfl
  have hu₀ : jointFine e Z₀ = 0 := by
    change tangentFieldCLM e (0 : G × Fin n → ℝ) = 0
    exact map_zero _
  have hz₀ : zeroInput Z = Z₀ := by rw [zeroInput_apply]; rfl
  rw [hz₀]
  simp only [observationChart, hu, hu₀, hv, Pi.zero_apply, smul_zero, Finset.sum_const_zero,
    zero_sub, norm_neg, Finset.sum_sub_distrib, ← Finset.sum_div]
  rw [show s = b⁻¹ from noise_sq hb]
  simp only [div_eq_mul_inv, inv_inv]
  ring

private theorem kineticChart_zero (T : Periods G) (e : Sph n) (κ : Lattice → ℝ)
    (σ s : ℝ) : kineticChart T e κ σ s 0 = 0 := by
  have hz (r : Lattice) (x : G) : pairGram T e r x 0 = 0 := by
    unfold pairGram
    change localGram (tangentFieldCLM e (0 : Fin 2 × Fin n → ℝ)) = 0
    rw [map_zero]
    funext ij
    simp [localGram]
  simp [kineticChart, hz, gramSpin_zero]

private theorem polynomialChart_zero (T : Periods G) (e : Sph n) (K : StepRules)
    (i : ℕ) (σ s : ℝ) : polynomialChart T e K i σ s 0 = 0 := by
  unfold polynomialChart
  apply Finset.sum_eq_zero
  intro p hp
  have hh : p.2 ≠ 0 := by
    rcases p with ⟨a,h⟩
    simp only [polyOrders, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp
    omega
  have hz (t : (Fin p.2 → Site 0 0 × Site 0 0) × ShapeComponent) (x : G) :
      shapeGram T e t.1 t.2 x 0 = 0 := by
    unfold shapeGram
    change localGram (tangentFieldCLM e (0 : PolyLeg p.2 × Fin n → ℝ)) = 0
    rw [map_zero]
    funext ij
    simp [localGram]
  have hpz : gramPolynomial p.2 0 = 0 := by
    simp [gramPolynomial, gramRelative_zero, hh]
  simp [shapeEval, hz, hpz]

theorem chartAction_reduction {L r : ℕ} [NeZero L] (D : SpinAuxiliary L r n)
    (grid : StepGrid) (K : StepRules) (i : ℕ) (κ : Lattice → ℝ)
    (f : (spinActionPatch D.σ 0 → Amb n) → ℝ) {A : ℕ → ℝ}
    (hgrid : grid.IsRegular A) (hn : 0 < n) (hb : 0 < D.b) (hσ : 0 < D.σ)
    (hQ : D.ops.avg = foldKernel ((spinAux L r).per 1).lift ((spinAux L r).per 0).proj grid.avg)
    (hH : D.ops.gram ((spinAux L r).per 0).step D.c₀ = fun x y =>
      foldKernel ((spinAux L r).per 0).lift ((spinAux L r).per 0).proj (convKer κ) x y +
        kerMul (kerT D.ops.avg) D.ops.avg x y)
    (hact : D.action = spinActionFold ((spinAux L r).per 0)
      (fun x q => spinActionMain K i D.σ D.b κ x q + spinActionTranslate f x q))
    (e : Sph n) (z : (spinAux L r).Grp 0 × Fin n → ℝ)
    (w : (spinAux L r).Grp 1 × Fin n → ℝ)
    (hz : ∀ x, ‖spinChartProject e z x‖ ≤ D.σ ^ 20)
    (hw : ∀ Y, ‖spinChartProject e w Y‖ ≤ D.σ ^ 20)
    (hgz : ∀ x, ‖spinNoise D.b • spinChartProject e z x‖ ≤ 1 / 2)
    (hgw : ∀ Y, ‖spinNoise D.b • spinChartProject e w Y‖ ≤ 1 / 2) :
    let X := spinAux L r
    let F := chartAction grid (X.per 0) (X.per 1) e K i κ D.σ (spinNoise D.b) f
    D.reducedPotential grid e (z,w) = F (Sum.elim z w) - F (Sum.elim 0 w) := by
  intro X F
  let g := spinNoise D.b
  let T := X.per 0
  let U := X.per 1
  let Z := Sum.elim z w
  let Z₀ := Sum.elim (0 : X.Grp 0 × Fin n → ℝ) w
  let q := spinChartReadAmbient e g D.σ z
  let V := D.outputAt e w
  let u := tangentFieldCLM e z
  let v := jointCoarse e Z
  have hg : 0 < g := inv_pos.mpr (Real.sqrt_pos.mpr hb)
  have hu₀ : tangentFieldCLM (J := X.Grp 0) e 0 = 0 := map_zero _
  have hZ : fineArray Z = z := by rw [fineArray_apply]; rfl
  have hZ₀ : fineArray Z₀ = 0 := by rw [fineArray_apply]; rfl
  have hu : jointFine e Z = u := rfl
  have hu' : jointFine e Z₀ = 0 := hu₀
  have hcoord (Y : X.Grp 1) : D.coords V Y = v Y := by
    rw [outputAt_coords D e w Y hg.ne' hσ (hw Y) ((hgw Y).trans (by norm_num))]
    by_cases hY : Y = 0 <;>
      simp [v, jointCoarse, Z, tangentFieldCLM_apply, hY, Function.comp_def]
  have hGaussian : spinChartQuadratic
      (spinCovCoords n (D.ops.gram T.step D.c₀))
        (fun i : X.Grp 0 × Fin n => ∑ Y, D.ops.avg Y i.1 * D.coords V Y i.2)
        (fun i : X.Grp 0 × Fin n => (spinChartProject e z i.1 : Amb n) i.2) =
    (∑ x, ∑ y, foldKernel T.lift T.proj (convKer κ) x y * inner ℝ (u x) (u y)) / 2 +
      (∑ Y, ‖(∑ x, D.ops.avg Y x • u x) - v Y‖ ^ 2) / 2 -
      (∑ Y, ‖v Y‖ ^ 2) / 2 := by
    rw [hH]
    simp_rw [hcoord, ← tangentFieldCLM_apply]
    exact gaussian_quadratic _ _ u v
  have hpoly := polynomial_read_scaled T e K i D.σ D.b z hb hσ hz
    (fun x => (hgz x).trans (by norm_num))
  have hk := kinetic_read_difference T e κ D.σ D.b z hb hσ hz
    (fun x => (hgz x).trans (by norm_num))
  have hobs := obs_cost_on_chart D grid hgrid hn e z w hσ hz hw hgz hgw
  have hred := reducedPotential_eq D grid e hσ z w hz
  have hkin : spinActionFold T (kineticPart D.σ D.b κ) q -
      spinActionFold T (kineticPart D.σ D.b κ) (fun _ => e) -
      (∑ x, ∑ y, foldKernel T.lift T.proj (convKer κ) x y * inner ℝ (u x) (u y)) / 2 =
        kineticChart T e κ D.σ (g^2) z + kineticTail T e κ D.σ z := hk
  have hspin : D.action q - D.action (fun _ => e) =
      (spinActionFold T (kineticPart D.σ D.b κ) q -
        spinActionFold T (kineticPart D.σ D.b κ) (fun _ => e)) +
      polynomialChart T e K i D.σ (g^2) z +
      (smoothChart T e D.σ g f z - smoothChart T e D.σ g f 0) := by
    rw [hact, spinActionFold_difference T K i D.σ D.b κ f q e, hpoly]
    simp only [smoothChart, spinChartRead_zero]
    rfl
  have hk0 := kineticChart_zero T e κ D.σ (g^2)
  have ht0 : kineticTail T e κ D.σ 0 = 0 := by simp [kineticTail]
  have hp0 := polynomialChart_zero T e K i D.σ (g^2)
  have ha0 : areaChart e (g^2) Z₀ = 0 := by
    simp [areaChart, hu']
  have ha : areaChart e (g^2) Z =
      (∑ x, Real.log (1 - g^2 * ‖spinChartProject e z x‖^2)) / 2 := by
    simp only [areaChart, hu, u, tangentFieldCLM_apply, Finset.sum_div]
    rfl
  have hobs' : -Real.log (X.locTransition (fun _ => grid) (fun _ => D.b) 0 q V) +
      Real.log (X.locTransition (fun _ => grid) (fun _ => D.b) 0 (fun _ => e) V) -
      (∑ Y, ‖(∑ x, D.ops.avg Y x • u x) - v Y‖^2) / 2 +
      (∑ Y, ‖v Y‖^2) / 2 =
        observationChart grid T U e (g^2) Z -
          observationChart grid T U e (g^2) Z₀ := by
    rw [hQ]
    have h := observationChart_difference grid T U e D.b hb z w
    change -Real.log (X.locTransition (fun _ => grid) (fun _ => D.b) 0 q V) -
      (-Real.log (X.locTransition (fun _ => grid) (fun _ => D.b) 0 (fun _ => e) V)) =
      D.b * ((∑ Y, gramObservation (templateWeight grid) (.inr ())
        (g^2 • blockGram grid T U Y e Z)) -
        (∑ Y, gramObservation (templateWeight grid) (.inr ())
          (g^2 • blockGram grid T U Y e (zeroInput Z)))) at hobs
    rw [sub_neg_eq_add] at hobs
    rw [hobs]
    exact h
  change D.reducedPotential grid e (z,w) = D.action q - D.action (fun _ => e) -
    Real.log (X.locTransition (fun _ => grid) (fun _ => D.b) 0 q V) +
    Real.log (X.locTransition (fun _ => grid) (fun _ => D.b) 0 (fun _ => e) V) +
    (∑ x, Real.log (1 - g^2 * ‖spinChartProject e z x‖^2)) / 2 -
    spinChartQuadratic (spinCovCoords n (D.ops.gram T.step D.c₀))
      (fun i : X.Grp 0 × Fin n => ∑ Y, D.ops.avg Y i.1 * D.coords V Y i.2)
      (fun i : X.Grp 0 × Fin n => (spinChartProject e z i.1 : Amb n) i.2) at hred
  rw [hspin,hGaussian] at hred
  change _ = chartAction grid T U e K i κ D.σ g f Z -
    chartAction grid T U e K i κ D.σ g f Z₀
  simp only [chartAction, hZ,hZ₀,hk0,ht0,hp0,ha0,ha,zero_add,add_zero]
  linarith only [hred,hkin,hobs']

end

end SigmaModel.SpinActionExpansion
