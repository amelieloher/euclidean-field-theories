module

public import SigmaModel.Statements.Euclid.Gibbs
public import SigmaModel.Statements.Euclid.Inverse
public import SigmaModel.Statements.Euclid.Covariance
public import SigmaModel.Statements.Euclid.Flow
public import SigmaModel.Statements.Euclid.Parameters
public import SigmaModel.Statements.Euclid.Response
public import SigmaModel.Statements.Euclid.TreeRecursion
public import SigmaModel.Statements.Bg.Gauss2.GaussianHomotopy
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Assembly of Euclidean background results
b.clk-tensor-resolvent, b.clk-stationary-coupling, b.grad.euclideanCore,
P2:L2616–2641, L3141–3145, L3597–3601.
Only the named background statements are assumed.
-/

@[expose] public section

open MeasureTheory Finset Filter
open scoped ContDiff ENNReal NNReal Topology

namespace SigmaModel

noncomputable section

theorem euclidInverseMean_assembly (hp : Bg.HasPolynomialJetsAlgebra.Stmt.{0}) :
    EuclidInverseMean.Stmt := by
  intro ι _ _ d j γ b W _ _ hW f u du hu A
  classical
  let v : EuclidCoords ι d → EuclidTensor ι d j := fun _ C => if C = A then 1 else 0
  have hv (C : EuclidIndex ι d j) : Bg.HasPolynomialJets (fun z => v z C) :=
    (hp W W hW.2.1 hW.2.1).2.2.1 _
  have hw := hu.2.2 v hv
  simpa [v, Bg.coordDeriv, fderiv_const] using hw

theorem euclidPoincare_assembly (hn : EuclidNormalize.Stmt)
    (hp : Bg.HasPolynomialJetsAlgebra.Stmt.{0}) (he : EuclidInverseExists.Stmt)
    (henergy : EuclidInverseEnergy.Stmt) (hc : EuclidCovarianceIdentity.Stmt) :
    EuclidPoincare.Stmt := by
  intro ι _ _ d γ b W f hb hW hf
  let μ := euclidLaw b W
  let s : EuclidCoords ι d → EuclidTensor ι d 1 := fun z A => euclidGrad f z (A 0)
  have hs : ∀ A, MemLp (fun z => s z A) 2 μ := by
    intro A
    exact (hn d γ b W hb hW).2.2.2 _ ((hp f f hf hf).2.2.2.2 (A 0)) 2
  obtain ⟨u, du, _, _, hu⟩ := he d 1 γ b W (by norm_num) hb hW s hs
  have hp' := (henergy d 1 γ b W (by norm_num) hb hW s u du hu).1
  have hc' := hc d γ b W f f hb hW hf hf u du hu
  change b * euclidCov μ f f ≤ γ⁻¹ * ∫ z, ∑ c, euclidGrad f z c ^ 2 ∂μ
  rw [hc']
  calc
    _ ≤ γ⁻¹ * (∫ z, ∑ A : EuclidIndex ι d 1, euclidGrad f z (A 0) ^ 2 ∂μ) := by
      simpa [s] using hp'
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [] with z
      exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (EuclidCoord ι d)) _ _ (fun _ => rfl)

theorem euclidVelocity_assembly (hn : EuclidNormalize.Stmt)
    (hp : Bg.HasPolynomialJetsAlgebra.Stmt.{0}) (hj : EuclidFamilyJets.Stmt)
    (he : EuclidInverseExists.Stmt) (hc : EuclidCovarianceIdentity.Stmt)
    (hd : EuclidExpectationDerivative.Stmt) : EuclidVelocityIdentity.Stmt := by
  intro ι κ _ _ _ _ d γ b U W hb hW θ hθ k
  let μ := euclidLaw b (W θ)
  let f := euclidJet W [k] [] θ
  have hw := hW.2.1 θ hθ
  have hf : Bg.HasPolynomialJets f := hj d U W hW.1 θ hθ [k] []
  let s : EuclidCoords ι d → EuclidTensor ι d 1 := fun z A => euclidGrad f z (A 0)
  have hs : ∀ A, MemLp (fun z => s z A) 2 μ := by
    intro A
    exact (hn d γ b (W θ) hb hw).2.2.2 _ ((hp f f hf hf).2.2.2.2 (A 0)) 2
  obtain ⟨u, du, huM, hduM, hu⟩ := he d 1 γ b (W θ) (by norm_num) hb hw s hs
  refine ⟨u, du, huM, hduM, hu, ?_⟩
  intro F hF
  have hF0 : Bg.HasPolynomialJets (F θ) := hj d U F hF θ hθ [] []
  have hF1 := hj d U F hF θ hθ [k] []
  have hI : Integrable (euclidJet F [k] [] θ) μ :=
    memLp_one_iff_integrable.mp ((hn d γ b (W θ) hb hw).2.2.2 _ hF1 1)
  have hPair : Integrable (fun z => ∑ A, u z A * euclidGrad (F θ) z (A 0)) μ := by
    apply integrable_finsetSum
    intro A _
    have hU := hu.1.1 A
    have hG := (hn d γ b (W θ) hb hw).2.2.2 _
      ((hp (F θ) (F θ) hF0 hF0).2.2.2.2 (A 0)) 2
    have hG' : MemLp (fun z => euclidGrad (F θ) z (A 0)) 2 μ := by simpa [μ, euclidGrad] using hG
    exact hU.integrable_mul hG'
  have hcov := hc d γ b (W θ) f (F θ) hb hw hf hF0 u du hu
  have hder := (hd d γ b U W F hb hW hF).2 θ hθ k
  rw [hder, hcov, integral_sub hI hPair]

private theorem euclidPairLp {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (μ : Measure Ω) (f g : Ω → E)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ z, inner ℝ (f z) (g z) ∂μ| ≤ euclidLp μ 2 f * euclidLp μ 2 g := by
  let F := hf.toLp f
  let G := hg.toLp g
  have he : (∫ z, inner ℝ (f z) (g z) ∂μ) = inner ℝ F G := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with z hfz hgz
    change (F : Ω → E) z = f z at hfz
    change (G : Ω → E) z = g z at hgz
    rw [hfz, hgz]
  rw [he]
  have hF : ‖F‖ = euclidLp μ 2 f := by
    rw [Lp.norm_def, euclidLp, eLpNorm_congr_ae hf.coeFn_toLp]
    rfl
  have hG : ‖G‖ = euclidLp μ 2 g := by
    rw [Lp.norm_def, euclidLp, eLpNorm_congr_ae hg.coeFn_toLp]
    rfl
  rw [← hF, ← hG]
  exact abs_real_inner_le_norm F G

private theorem euclidBlock_one_norm {ι : Type} [Fintype ι] {d : ℕ}
    (v : EuclidCoords ι d) (x : Fin 1 → ι) :
    ‖euclidBlock (fun A => v (A 0)) x‖ = ‖euclidSite v (x 0)‖ := by
  simp only [euclidBlock, euclidSite, EuclideanSpace.norm_eq]
  congr 1
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin d)) _ _ (fun _ => rfl)

private theorem euclidBlock_one_lp {ι : Type} [Fintype ι] {d : ℕ}
    {μ : Measure (EuclidCoords ι d)} (v : EuclidCoords ι d → EuclidCoords ι d)
    (x : Fin 1 → ι) (h : ∀ c, MemLp (fun z => v z c) 2 μ) :
    euclidLp μ 2 (fun z => euclidBlock (fun A => v z (A 0)) x) =
      euclidLp μ 2 (fun z => euclidSite (v z) (x 0)) := by
  have h1 : MemLp (fun z => euclidBlock (fun A => v z (A 0)) x) 2 μ :=
    MemLp.of_eval_piLp fun a => h (x 0, a 0)
  have h2 : MemLp (fun z => euclidSite (v z) (x 0)) 2 μ :=
    MemLp.of_eval_piLp fun a => h (x 0, a)
  unfold euclidLp
  rw [eLpNorm_congr_norm_ae h1.aestronglyMeasurable h2.aestronglyMeasurable
    (ae_of_all _ (fun z => euclidBlock_one_norm (v z) x))]

theorem euclidWeightedCovariance_assembly (hn : EuclidNormalize.Stmt)
    (hp : Bg.HasPolynomialJetsAlgebra.Stmt.{0}) (he : EuclidInverseExists.Stmt)
    (hi : EuclidWeightedInverse.Stmt) (hc : EuclidCovarianceIdentity.Stmt) :
    EuclidWeightedCovariance.Stmt := by
  intro ι _ _ _ d γ a M b W f h B hb hW hB hf hh
  let μ := euclidLaw b W
  let F := euclidGrad f
  let H := euclidGrad h
  let s : EuclidCoords ι d → EuclidTensor ι d 1 := fun z A => F z (A 0)
  have hF : ∀ c, MemLp (fun z => F z c) 2 μ := by
    intro c
    exact (hn d γ b W hb hW).2.2.2 _ ((hp f f hf hf).2.2.2.2 c) 2
  have hH : ∀ c, MemLp (fun z => H z c) 2 μ := by
    intro c
    exact (hn d γ b W hb hW).2.2.2 _ ((hp h h hh hh).2.2.2.2 c) 2
  obtain ⟨u, du, _, _, hu⟩ := he d 1 γ b W (by norm_num) hb hW s (fun A => hF (A 0))
  let U : EuclidCoords ι d → EuclidCoords ι d := fun z c => u z (fun _ => c)
  have hU : ∀ c, MemLp (fun z => U z c) 2 μ := fun c => hu.1.1 (fun _ => c)
  have hsource : ∀ y, MemLp (fun z => euclidBlock (s z) y) 2 μ :=
    fun y => MemLp.of_eval_piLp fun k => hF (y 0, k 0)
  have hlocal := hi d 1 γ a M b W B (by norm_num) hb hW hB s u du hu 2
    (by norm_num) hsource
  have hu_eq : ∀ z A, u z A = U z (A 0) := by
    intro z A
    change u z A = u z (fun _ => A 0)
    congr 1
    funext k
    exact congrArg A (Subsingleton.elim k 0)
  have hblock (x : ι) :
      euclidLp μ 2 (fun z => euclidSite (U z) x) ≤
        ∑ y, euclidKernel γ a M x y * euclidLp μ 2 (fun z => euclidSite (F z) y) := by
    have hx := (hlocal (fun _ => x)).2
    have hrewrite :
        (fun z => euclidBlock (u z) (fun _ => x)) =
          (fun z => euclidBlock (fun A => U z (A 0)) (fun _ => x)) := by
      funext z
      congr 1
      funext A
      exact hu_eq z A
    rw [hrewrite, euclidBlock_one_lp U (fun _ => x) hU] at hx
    have hx' : euclidLp μ 2 (fun z => euclidSite (U z) x) ≤
        2 / γ * ∑ y : Fin 1 → ι, Real.exp (-euclidRate γ a M * dist x (y 0)) *
          euclidLp μ 2 (fun z => euclidBlock (fun A => F z (A 0)) y) := by
      simpa only [Nat.cast_one, one_mul, s, euclidDist, Fin.sum_univ_one] using hx
    simp_rw [euclidBlock_one_lp F _ hF] at hx'
    have hsum : (∑ y : Fin 1 → ι, Real.exp (-euclidRate γ a M * dist x (y 0)) *
          euclidLp μ 2 (fun z => euclidSite (F z) (y 0))) =
        ∑ y : ι, Real.exp (-euclidRate γ a M * dist x y) *
          euclidLp μ 2 (fun z => euclidSite (F z) y) :=
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι) _ _ (fun _ => rfl)
    rw [hsum] at hx'
    simpa only [euclidKernel, mul_sum, mul_assoc] using hx'
  let P := fun (z : EuclidCoords ι d) x =>
    inner ℝ (euclidSite (U z) x) (euclidSite (H z) x)
  have hPformula (z : EuclidCoords ι d) (x : ι) :
      P z x = ∑ k, U z (x,k) * H z (x,k) := by
    simp [P, euclidSite, PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  have hP (x : ι) : Integrable (fun z => P z x) μ := by
    simp_rw [hPformula]
    apply integrable_finsetSum
    intro k _
    exact (hU (x,k)).integrable_mul (hH (x,k))
  have hPintegral (x : ι) :
      |∫ z, P z x ∂μ| ≤ euclidLp μ 2 (fun z => euclidSite (U z) x) *
        euclidLp μ 2 (fun z => euclidSite (H z) x) :=
    euclidPairLp μ _ _ (MemLp.of_eval_piLp fun k => hU (x,k))
      (MemLp.of_eval_piLp fun k => hH (x,k))
  have hpair : (∫ z, ∑ A, u z A * euclidGrad h z (A 0) ∂μ) =
      ∑ x, ∫ z, P z x ∂μ := by
    rw [← integral_finsetSum _ (fun x _ => hP x)]
    apply integral_congr_ae
    filter_upwards [] with z
    simp only [hu_eq, hPformula]
    calc
      _ = ∑ c : EuclidCoord ι d, U z c * H z c :=
        Fintype.sum_equiv (Equiv.funUnique (Fin 1) (EuclidCoord ι d)) _ _ (fun _ => rfl)
      _ = _ := Fintype.sum_prod_type _
  have hcov := hc d γ b W f h hb hW hf hh u du hu
  change b * |euclidCov μ f h| ≤ _
  have habs : b * |euclidCov μ f h| = |b * euclidCov μ f h| := by
    rw [abs_mul, abs_of_pos hb]
  rw [habs, hcov, hpair]
  calc
    _ ≤ ∑ x, |∫ z, P z x ∂μ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, (∑ y, euclidKernel γ a M x y *
        euclidLp μ 2 (fun z => euclidSite (F z) y)) *
          euclidLp μ 2 (fun z => euclidSite (H z) x) := by
      apply Finset.sum_le_sum
      intro x _
      exact (hPintegral x).trans
        (mul_le_mul_of_nonneg_right (hblock x) ENNReal.toReal_nonneg)
    _ = _ := by
      simp_rw [sum_mul]
      rw [Finset.sum_comm]
      simp only [euclidKernel, dist_comm, F, H]
      rfl


private theorem euclidParamPartial_append {κ : Type} [Fintype κ] [DecidableEq κ]
    (f : (κ → ℝ) → ℝ) (J K : List κ) :
    euclidParamPartial f (J ++ K) = euclidParamPartial (euclidParamPartial f K) J := by
  induction J with
  | nil => rfl
  | cons a J ih =>
    simp only [List.cons_append, euclidParamPartial, ih]

private theorem euclidParamPartial_congr {κ : Type} [Fintype κ] [DecidableEq κ]
    {U : Set (κ → ℝ)} {f g : (κ → ℝ) → ℝ} (hU : IsOpen U)
    (h : Set.EqOn f g U) (J : List κ) :
    Set.EqOn (euclidParamPartial f J) (euclidParamPartial g J) U := by
  induction J with
  | nil => exact h
  | cons a J ih =>
    intro θ hθ
    have he : euclidParamPartial f J =ᶠ[𝓝 θ] euclidParamPartial g J :=
      by
        filter_upwards [hU.mem_nhds hθ] with u hu
        exact ih hu
    simp only [euclidParamPartial, Bg.coordDeriv, Filter.EventuallyEq.fderiv_eq he]

theorem euclidFiniteTree_assembly (hr : EuclidRootEstimate.Stmt)
    (ht : EuclidRecursionToTree.Stmt) : EuclidFiniteTree.Stmt := by
  intro ι κ _ _ _ _ _ d γ a M b U W N X hb hN hW hX θ hθ B hB m label A hA t ht0
  apply (hr d γ a M b U W N X hb hN hW hX θ hθ B hB m label A hA t ht0).trans
  apply ht d m label (euclidKernel γ a M) A
  · intro x y
    have hγ : 0 < γ := (hW.2.1 θ hθ).1
    unfold euclidKernel
    positivity
  · exact hA.1
  · exact hA.2.1

theorem euclidLogTree_assembly (hn : EuclidNoiseExists.Stmt)
    (hf : EuclidParamFlowExists.Stmt) (hl : EuclidParamMeanLimit.Stmt)
    (ht : EuclidFiniteTree.Stmt) (hd : EuclidLogDerivative.Stmt) : EuclidLogTree.Stmt := by
  intro ι κ _ _ _ _ _ d γ a M b U W hb hW θ hθ B hB m label A hA
  obtain ⟨N, hN⟩ := hn ι d b hb
  obtain ⟨X, hX⟩ := hf d γ b U W N hb hN hW
  let J := List.ofFn (fun i : Fin m => label i.castSucc)
  let k := label (Fin.last m)
  let bare := ∫ z, euclidJet W (List.ofFn label) [] θ z ∂euclidLaw b (W θ)
  let bound := euclidTreeMajorant d label (euclidKernel γ a M) A
  let E := fun u => ∫ z, euclidJet W [k] [] u z ∂euclidLaw b (W u)
  let L := fun u => euclidFreeEnergy b (W u)
  have hlim := (hl d γ b U W N X hb hN hW hX θ hθ k).2 J
  have hlim' : Tendsto (fun t => |euclidParamPartial (euclidFlowMean b W N X θ k t) J θ -
      bare|) atTop (𝓝 |euclidParamPartial E J θ - bare|) :=
    (hlim.sub tendsto_const_nhds).abs
  have hle : |euclidParamPartial E J θ - bare| ≤ bound := by
    apply le_of_tendsto hlim'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht0
    exact ht d γ a M b U W N X hb hN hW hX θ hθ B hB m label A hA t ht0
  have hder : Set.EqOn (Bg.coordDeriv k L) E U := fun t htu =>
    (hd d γ b U W hb hW).2 t htu k
  have heq := euclidParamPartial_congr hW.1.1 hder J hθ
  change |euclidParamPartial L (List.ofFn label) θ - bare| ≤ bound
  rw [List.ofFn_succ', List.concat_eq_append, euclidParamPartial_append]
  change |euclidParamPartial (Bg.coordDeriv k L) J θ - bare| ≤ bound
  rwa [heq]

end

end SigmaModel
