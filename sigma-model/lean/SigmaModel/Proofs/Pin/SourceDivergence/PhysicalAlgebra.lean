module

public import SigmaModel.Proofs.Pin.SourceDivergence.PhysicalError
public import SigmaModel.Proofs.Pin.SourceDivergence.RotationBounds
public import SigmaModel.Proofs.Pin.SourceDivergence.Germs

/-! PinSourceDivergence, L4443–L4457. Separate the output-only terms of the
vertical and bracket sources and bound the remaining finite sums. -/

public section

namespace SigmaModel.PinSourceDivergenceProof

open Bg Filter LiftUncutSmoothProof LiftFlatScore
open scoped Matrix Topology RealInnerProductSpace

noncomputable section

theorem basisDeriv_add_germ {X : Type} [Fintype X] {n : ℕ}
    (a : LiftLabel X n) (q : Config X n) (F G : Config X n → ℝ)
    (f g : (X → Amb n) → ℝ) (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (he : (fun q => f (ambientConfig q)) =ᶠ[𝓝 q] F)
    (he' : (fun q => g (ambientConfig q)) =ᶠ[𝓝 q] G) :
    liftBasisDeriv a (fun q => F q + G q) q =
      liftBasisDeriv a F q + liftBasisDeriv a G q := by
  classical
  rw [basisDeriv_germ a q he hf, basisDeriv_germ a q he' hg]
  have ht : ∀ᶠ v in 𝓝 q, (f+g) (ambientConfig v) = F v + G v := he.add he'
  rw [basisDeriv_germ a q ht (hf.add hg)]
  unfold rotDeriv
  rw [fderiv_add (hf _) (hg _)]
  rfl

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

theorem along_split (hn : 3 ≤ n) (hr : ChartReady D)
    {φ : ℝ → ℝ} {A : ℕ → ℝ} {F : FormClass} {σpoly : ℕ → ℕ → ℝ}
    {Bpoly : ℝ} {d : ℕ → ℕ} {Cjet : ℕ → ℝ} {c C : ℝ}
    (hc : 0 < c) (hcC : c ≤ C) (hl : D.IsLocal φ A F σpoly Bpoly d Cjet)
    (hupper : D.upper = C) (hspec : ∀ V, MatrixInSpectralInterval c C (D.chart.precision V))
    (e : Sph n) (q : Config (Fine D) n) (V : Config (Coarse D) n)
    (hp : LiftCoherentPair D e q V) (α : LiftLabel (Coarse D) n)
    (B : LiftLabel (Coarse D) n → ℝ) :
    liftAlong D.uncut B (jointDefect D α) q V =
      liftAlong D.uncut B (physicalError D α) q V +
      ∑ a, B a * liftBasisDeriv a (outputDefect D α) V := by
  obtain ⟨g,hg,he⟩ := physicalError_germ D hn hr hc hcC hl hupper hspec e q V hp α
  obtain ⟨f,hf,he'⟩ := outputDefect_germ D hn hr hc hcC hl hupper hspec e V hp.1 α
  have hsplit : jointDefect D α = fun q V => physicalError D α q V + outputDefect D α V := by
    funext q V
    simp [physicalError]
  have hleft (a : LiftLabel (Fine D) n) :
      liftBasisDeriv a (fun q => jointDefect D α q V) q =
        liftBasisDeriv a (fun q => physicalError D α q V) q := by
    rw [hsplit]
    have h := basisDeriv_add_germ a q (fun r => physicalError D α r V)
      (fun _ => outputDefect D α V) (fun u => g (u,ambientConfig V))
      (fun _ => outputDefect D α V)
      ((hg.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp))
      (differentiable_const _)
      (he.comp_tendsto (continuousAt_id.prodMk continuousAt_const).tendsto)
      (Filter.EventuallyEq.rfl)
    rw [h]
    have hc' : liftBasisDeriv a (fun _ : Config (Fine D) n => outputDefect D α V) q = 0 := by
      rw [Tools.liftBasisDeriv_eq_rotDeriv a (F := fun _ => outputDefect D α V)
        (differentiable_const _)]
      simp [rotDeriv]
    rw [hc', add_zero]
  have hright (a : LiftLabel (Coarse D) n) :
      liftBasisDeriv a (jointDefect D α q) V =
        liftBasisDeriv a (physicalError D α q) V + liftBasisDeriv a (outputDefect D α) V := by
    rw [hsplit]
    exact basisDeriv_add_germ a V (physicalError D α q) (outputDefect D α)
      (fun u => g (ambientConfig q,u)) f
      ((hg.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp))
      (hf.differentiable (by simp))
      (he.comp_tendsto (continuousAt_const.prodMk continuousAt_id).tendsto) he'
  unfold liftAlong
  simp_rw [hleft, hright, mul_add, Finset.sum_add_distrib]
  ring

theorem vertical_output_zero (hn : 3 ≤ n) (hr : ChartReady D)
    {φ : ℝ → ℝ} {A : ℕ → ℝ} {F : FormClass} {σpoly : ℕ → ℕ → ℝ}
    {Bpoly : ℝ} {d : ℕ → ℕ} {Cjet : ℕ → ℝ}
    (hl : D.IsLocal φ A F σpoly Bpoly d Cjet)
    (q : Config (Fine D) n) (V : Config (Coarse D) n) (α : LiftLabel (Coarse D) n) :
    (∑ a, pinVertical V (pinBasis α) a *
      liftBasisDeriv a (fun W => D.chart.action q + D.chart.cost q W) V) = 0 := by
  classical
  let _ : DecidableEq (Coarse D) := Classical.decEq _
  obtain ⟨g,hg,he⟩ := LiftUncut.joint_extension D hn hl.2.1 hl.2.2.1
    hl.2.2.2.2.1 hl.2.2.2.2.2.2.1 (by linarith [hr.log_ge]) hr.hb
  let f : (Coarse D → Amb n) → ℝ := fun v => g (ambientConfig q,v)
  have hf : Differentiable ℝ f :=
    (hg.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have he' : (fun W => D.chart.action q + D.chart.cost q W) =
      fun W => f (ambientConfig W) := funext fun W => (he q W).symm
  rw [he']
  simp_rw [Tools.liftBasisDeriv_eq_rotDeriv _ hf, rotDeriv]
  let Df := fderiv ℝ f (ambientConfig V)
  have hh (a : LiftLabel (Coarse D) n) :
      pinVertical V (pinBasis α) a * Df (siteGenerator a.1 (planeGenerator a.2)
        (ambientConfig V)) = Df (pinVertical V (pinBasis α) a •
        siteGenerator a.1 (planeGenerator a.2) (ambientConfig V)) := by
    rw [map_smul, smul_eq_mul]
  change (∑ a, pinVertical V (pinBasis α) a * Df
    (siteGenerator a.1 (planeGenerator a.2) (ambientConfig V))) = _
  simp_rw [hh]
  rw [← map_sum]
  have hz : (∑ a, pinVertical V (pinBasis α) a •
      siteGenerator a.1 (planeGenerator a.2) (ambientConfig V)) = 0 := by
    funext x
    rw [Finset.sum_apply, Fintype.sum_prod_type, Finset.sum_eq_single x]
    · change _ = 0
      simp only [Pi.smul_apply, siteGenerator, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.single_apply, Pi.single_eq_same, ContinuousLinearMap.proj_apply]
      have h := (CostFixedRotation.vertical_properties V (pinBasis α) x).1
      simpa only [liftGenerator, sum_apply, smul_apply, ambientConfig] using h
    · intro b _ hb
      simp [siteGenerator, Ne.symm hb]
    · simp
  rw [hz, map_zero]

/-- Bound one lifted basis rotation of a function whose physical first derivatives
are bounded by a common constant. -/
theorem along_basis_bound {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}
    (U : LiftKernel X Y n) (q : Config X n) (V : Config Y n) (a : LiftLabel Y n)
    (F : Config X n → Config Y n → ℝ) (N B : ℝ)
    (hN : ∀ b, |U q V b a| ≤ N)
    (hleft : ∀ b, |liftBasisDeriv b (fun r => F r V) q| ≤ B)
    (hright : ∀ b, |liftBasisDeriv b (F q) V| ≤ B) :
    |liftAlong U (pinBasis a) F q V| ≤ ((Fintype.card (LiftLabel X n) : ℝ)*N+1)*B := by
  classical
  unfold liftAlong
  simp only [pinBasis, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_zero, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, ite_mul, zero_mul, one_mul]
  refine (abs_add_le _ _).trans ?_
  have h : |∑ b, U q V b a * liftBasisDeriv b (fun r => F r V) q| ≤
      ∑ _ : LiftLabel X n, N*B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [abs_mul]
    exact mul_le_mul (hN b) (hleft b) (abs_nonneg _) (le_trans (abs_nonneg _) (hN b))
  calc
    _ ≤ (∑ _ : LiftLabel X n, N*B) + B := add_le_add h (hright a)
    _ = _ := by simp; ring

@[expose] def sourceOutput (V : Config (Coarse D) n) (S : PinSource (Coarse D) n) : ℝ :=
  match S with
  | .inl α => ∑ a, pinVertical V (pinBasis α) a * outputDefect D a V
  | .inr (α,β) =>
    (∑ a, pinBasis α a * liftBasisDeriv a (outputDefect D β) V) -
    (∑ a, pinBasis β a * liftBasisDeriv a (outputDefect D α) V) +
    ∑ a, pinComm (pinBasis α) (pinBasis β) a * outputDefect D a V

theorem physical_source_bound (hn : 3 ≤ n) (hr : ChartReady D)
    {φ : ℝ → ℝ} {A : ℕ → ℝ} {F : FormClass} {σpoly : ℕ → ℕ → ℝ}
    {Bpoly : ℝ} {d : ℕ → ℕ} {Cjet : ℕ → ℝ} {c C : ℝ}
    (hc : 0 < c) (hcC : c ≤ C) (hl : D.IsLocal φ A F σpoly Bpoly d Cjet)
    (hupper : D.upper = C) (hspec : ∀ V, MatrixInSpectralInterval c C (D.chart.precision V))
    (e : Sph n) (q : Config (Fine D) n) (V : Config (Coarse D) n)
    (hp : LiftCoherentPair D e q V) (S : PinSource (Coarse D) n) (N B T : ℝ)
    (hN : 0 ≤ N) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (hU : ∀ a b, |D.uncut q V a b| ≤ N)
    (hval : ∀ α, |physicalError D α q V| ≤ B)
    (hleft : ∀ α a, |liftBasisDeriv a (fun r => physicalError D α r V) q| ≤ T)
    (hright : ∀ α a, |liftBasisDeriv a (physicalError D α q) V| ≤ T) :
    |liftDiv (fun q => D.chart.action q + D.chart.cost q V)
      (fun q => pinSource D.uncut q V S) q - sourceOutput D V S| ≤
      2*((Fintype.card (LiftLabel (Fine D) n) : ℝ)*N+1)*T +
        2*(Fintype.card (LiftLabel (Coarse D) n) : ℝ)*B := by
  classical
  let P := fun q V => D.chart.action q + D.chart.cost q V
  have hlinear (A' : LiftLabel (Coarse D) n → ℝ) :
      liftJointDiv P D.uncut A' q V = ∑ a, A' a * jointDefect D a q V :=
    uncut_div_linear D hn hr hc hcC hl hupper hspec e q V hp A'
  have hdiff (A' : LiftLabel (Coarse D) n → ℝ) :
      liftJointDiv P D.uncut A' q V - ∑ a, A' a * outputDefect D a V =
        ∑ a, A' a * physicalError D a q V := by
    rw [hlinear, ← Finset.sum_sub_distrib]
    simp only [physicalError, mul_sub]
  have hsum (A' : LiftLabel (Coarse D) n → ℝ) (R : ℝ) (hR : 0 ≤ R)
      (hA' : ∀ a, |A' a| ≤ R) :
      |∑ a, A' a * physicalError D a q V| ≤
        (Fintype.card (LiftLabel (Coarse D) n) : ℝ)*R*B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : LiftLabel (Coarse D) n, R*B := by
        apply Finset.sum_le_sum
        intro a _
        rw [abs_mul]
        exact mul_le_mul (hA' a) (hval a) (abs_nonneg _) hR
      _ = _ := by simp; ring
  cases S with
  | inl α =>
    let A' := pinVertical V (pinBasis α)
    have hzero := vertical_output_zero D hn hr hl q V α
    have he : liftDiv (fun r => P r V) (fun r => D.uncut r V *ᵥ A') q =
        liftJointDiv P D.uncut A' q V := by
      unfold liftJointDiv
      rw [hzero, add_zero]
    change |liftDiv (fun r => P r V) (fun r => D.uncut r V *ᵥ A') q -
      ∑ a, A' a * outputDefect D a V| ≤ _
    rw [he, hdiff]
    exact (hsum A' 1 zero_le_one (vertical_basis_bound V α)).trans (by
      have hcard : 0 ≤ (Fintype.card (LiftLabel (Coarse D) n) : ℝ) := by positivity
      nlinarith [mul_nonneg hcard hB,
        mul_nonneg (show 0 ≤ (Fintype.card (LiftLabel (Fine D) n) : ℝ)*N+1 by positivity) hT])
  | inr ab =>
    obtain ⟨α,β⟩ := ab
    let A' := pinBasis α
    let B' := pinBasis β
    have hb := uncut_bracket_divergence D hn hr hc hcC hl hupper hspec e q V hp A' B'
    change |liftDiv (fun r => P r V) (fun r => pinBracket D.uncut A' B' r V) q -
      ((∑ a, A' a * liftBasisDeriv a (outputDefect D β) V) -
        (∑ a, B' a * liftBasisDeriv a (outputDefect D α) V) +
          ∑ a, pinComm A' B' a * outputDefect D a V)| ≤ _
    change liftDiv (fun r => P r V) (fun r => pinBracket D.uncut A' B' r V) q =
      liftAlong D.uncut A' (jointDefect D β) q V -
      liftAlong D.uncut B' (jointDefect D α) q V +
        liftJointDiv P D.uncut (pinComm A' B') q V at hb
    rw [hb, along_split D hn hr hc hcC hl hupper hspec e q V hp β A',
      along_split D hn hr hc hcC hl hupper hspec e q V hp α B']
    have he : liftAlong D.uncut A' (physicalError D β) q V +
          (∑ a, A' a * liftBasisDeriv a (outputDefect D β) V) -
        (liftAlong D.uncut B' (physicalError D α) q V +
          ∑ a, B' a * liftBasisDeriv a (outputDefect D α) V) +
        liftJointDiv P D.uncut (pinComm A' B') q V -
        ((∑ a, A' a * liftBasisDeriv a (outputDefect D β) V) -
          (∑ a, B' a * liftBasisDeriv a (outputDefect D α) V) +
          ∑ a, pinComm A' B' a * outputDefect D a V) =
        liftAlong D.uncut A' (physicalError D β) q V -
        liftAlong D.uncut B' (physicalError D α) q V +
          (liftJointDiv P D.uncut (pinComm A' B') q V -
            ∑ a, pinComm A' B' a * outputDefect D a V) := by ring
    rw [he, hdiff]
    have h₁ := along_basis_bound D.uncut q V α (physicalError D β) N T
      (fun b => hU b α) (hleft β) (hright β)
    have h₂ := along_basis_bound D.uncut q V β (physicalError D α) N T
      (fun b => hU b β) (hleft α) (hright α)
    have h₃ := hsum (pinComm A' B') 2 (by norm_num) (comm_basis_bound α β)
    have hab : |liftAlong D.uncut A' (physicalError D β) q V -
        liftAlong D.uncut B' (physicalError D α) q V| ≤
        |liftAlong D.uncut A' (physicalError D β) q V| +
          |liftAlong D.uncut B' (physicalError D α) q V| := by
      simpa using (abs_sub_le
        (liftAlong D.uncut A' (physicalError D β) q V) 0
        (liftAlong D.uncut B' (physicalError D α) q V))
    refine (abs_add_le _ _).trans ((add_le_add (hab.trans (add_le_add h₁ h₂)) h₃).trans ?_)
    ring_nf
    exact le_rfl

end

end SigmaModel.PinSourceDivergenceProof

