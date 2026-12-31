module

public import SigmaModel.Statements.Stiff.Inverse
public import SigmaModel.Proofs.Euclid.Flow.Exists
public import SigmaModel.Proofs.Euclid.Noise.Exists
public import SigmaModel.Proofs.Euclid.Pair.Closed.EuclidPairExists
public import SigmaModel.Proofs.Euclid.Pair.Closed.EuclidPairResponse
public import SigmaModel.Proofs.Euclid.Pair.Distance
public import SigmaModel.Proofs.Euclid.Weighted.Inverse
public import SigmaModel.Proofs.Euclid.Inverse.Exists

/-!
# ConditionalInverse: the stationary coordinate and response estimates
P2:L2566–2586. One law serves all source terms and exponents.
-/

public section

namespace SigmaModel.ConditionalInverse

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

/-- One common-noise law, with the noise and flows retained for response comparisons. -/
structure GibbsPair (b : ℝ) (W V : EuclidCoords ι d → ℝ) where
  noise : EuclidNoise ι d
  left : EuclidFlow noise
  right : EuclidFlow noise
  measure : Measure (EuclidCoords ι d × EuclidCoords ι d)
  brownian : noise.IsBrownian b
  left_solution : left.IsSolution noise W
  right_solution : right.IsSolution noise V
  coupling : Bg.IsCoupling (euclidLaw b W) (euclidLaw b V) measure
  stationary : EuclidPairStationary noise left right measure

/-- Construct the joint law before fixing any response source. -/
theorem gibbsPair_exists {b γ : ℝ} {W V : EuclidCoords ι d → ℝ}
    (hb : 0 < b) (hW : EuclidPotential W γ) (hV : EuclidPotential V γ) :
    Nonempty (GibbsPair b W V) := by
  obtain ⟨N, hN⟩ := EuclidNoiseExists.proof ι d b hb
  obtain ⟨X, hX, _⟩ := EuclidFlowExists.proof d γ b W N hb hN hW
  obtain ⟨Y, hY, _⟩ := EuclidFlowExists.proof d γ b V N hb hN hV
  obtain ⟨ν, hν, hs⟩ := EuclidPairExists.proof d γ b W V N X Y hb hN hW hV hX hY
  exact ⟨⟨N, X, Y, ν, hN, hX, hY, hν, hs⟩⟩

omit [Fintype ι] [DecidableEq ι] in
private theorem block_one_lp {μ : Measure (EuclidCoords ι d)} {p : ℝ≥0}
    (v : EuclidCoords ι d → EuclidCoords ι d) (x : Fin 1 → ι)
    (h : ∀ c, MemLp (fun z => v z c) (p : ℝ≥0∞) μ) :
    euclidLp μ p (fun z => euclidBlock (fun A => v z (A 0)) x) =
      euclidLp μ p (fun z => euclidSite (v z) (x 0)) := by
  have h1 : MemLp (fun z => euclidBlock (fun A => v z (A 0)) x) (p : ℝ≥0∞) μ :=
    MemLp.of_eval_piLp fun a => h (x 0, a 0)
  have h2 : MemLp (fun z => euclidSite (v z) (x 0)) (p : ℝ≥0∞) μ :=
    MemLp.of_eval_piLp fun a => h (x 0, a)
  unfold euclidLp
  rw [eLpNorm_congr_norm_ae h1.aestronglyMeasurable h2.aestronglyMeasurable]
  exact ae_of_all _ (fun z => by
    simp only [euclidBlock, euclidSite, EuclideanSpace.norm_eq]
    congr 1
    exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin d)) _ _ (fun _ => rfl))

/-- The tensor inverse for a single slot in the site norm. -/
theorem vector_inverse [PseudoMetricSpace ι]
    {γ a B b : ℝ} {W : EuclidCoords ι d → ℝ} {H : ι → ι → ℝ}
    (hb : 0 < b) (hW : EuclidPotential W γ) (hH : EuclidRange W H a B)
    (f : EuclidCoords ι d → EuclidCoords ι d)
    (hf : ∀ c, Bg.HasPolynomialJets (fun z => f z c)) :
    ∃ u du, StronglyMeasurable u ∧
      EuclidSolves (j := 1) b W (fun z A => f z (A 0)) u du ∧
      ∀ (p : ℝ≥0), 2 ≤ p → ∀ x,
        let U : EuclidCoords ι d → EuclidCoords ι d := fun z c => u z (fun _ => c)
        MemLp (fun z => euclidSite (U z) x) (p : ℝ≥0∞) (euclidLaw b W) ∧
        euclidLp (euclidLaw b W) p (fun z => euclidSite (U z) x) ≤
          ∑ y, euclidKernel γ a B x y *
            euclidLp (euclidLaw b W) p (fun z => euclidSite (f z) y) := by
  let μ := euclidLaw b W
  let F : EuclidCoords ι d → EuclidTensor ι d 1 := fun z A => f z (A 0)
  have hfLp (p : ℝ≥0) (c : EuclidCoord ι d) :
      MemLp (fun z => f z c) (p : ℝ≥0∞) μ :=
    (EuclidNormalize.proof d γ b W hb hW).2.2.2 _ (hf c) p
  obtain ⟨u, du, hu, _, hsolve⟩ := EuclidInverseExists.proof d 1 γ b W (by norm_num) hb hW F
    (fun A => hfLp 2 (A 0))
  refine ⟨u, du, hu, hsolve, ?_⟩
  intro p hp x
  let U : EuclidCoords ι d → EuclidCoords ι d := fun z c => u z (fun _ => c)
  have heq (z) (A : EuclidIndex ι d 1) : u z A = U z (A 0) := by
    change u z A = u z (fun _ => A 0)
    congr 1
    funext k
    exact congrArg A (Subsingleton.elim k 0)
  have hlocal := EuclidWeightedInverse.proof d 1 γ a B b W H (by norm_num) hb hW hH
    F u du hsolve p hp (fun y => MemLp.of_eval_piLp fun k => hfLp p (y 0, k 0)) (fun _ => x)
  have huLp (k : EuclidCoord ι d) : MemLp (fun z => U z k) (p : ℝ≥0∞) μ := by
    have h := EuclidWeightedInverse.proof d 1 γ a B b W H (by norm_num) hb hW hH
      F u du hsolve p hp (fun y => MemLp.of_eval_piLp fun j => hfLp p (y 0, j 0)) (fun _ => k.1)
    exact h.1.eval_piLp (fun _ => k.2)
  refine ⟨MemLp.of_eval_piLp fun k => huLp (x,k), ?_⟩
  have hleft :
      (fun z => euclidBlock (u z) (fun _ => x)) =
        (fun z => euclidBlock (fun A => U z (A 0)) (fun _ => x)) := by
    funext z
    exact congrArg (fun s => euclidBlock s (fun _ => x)) (funext (heq z))
  have h := hlocal.2
  rw [hleft, block_one_lp U _ huLp] at h
  have h' : euclidLp μ p (fun z => euclidSite (U z) x) ≤
      2 / γ * ∑ y : Fin 1 → ι, Real.exp (-euclidRate γ a B * dist x (y 0)) *
        euclidLp μ p (fun z => euclidBlock (fun A => f z (A 0)) y) := by
    simpa only [Nat.cast_one, one_mul, F, euclidDist, Fin.sum_univ_one] using h
  simp_rw [block_one_lp f _ (hfLp p)] at h'
  have hsum : (∑ y : Fin 1 → ι, Real.exp (-euclidRate γ a B * dist x (y 0)) *
      euclidLp μ p (fun z => euclidSite (f z) (y 0))) =
      ∑ y : ι, Real.exp (-euclidRate γ a B * dist x y) *
        euclidLp μ p (fun z => euclidSite (f z) y) :=
    Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι) _ _ (fun _ => rfl)
  rw [hsum] at h'
  simpa only [euclidKernel, Finset.mul_sum, mul_assoc] using h'

/-- A uniform force estimate under the right marginal gives coordinate proximity. -/
theorem GibbsPair.coordinate_bound [PseudoMetricSpace ι]
    {γ a B b : ℝ} {W V : EuclidCoords ι d → ℝ} {H : ι → ι → ℝ}
    (P : GibbsPair b W V) (hb : 0 < b)
    (hW : EuclidPotential W γ) (hV : EuclidPotential V γ)
    (hH : EuclidRange W H a B) {S ε : ℝ} (hε : 0 ≤ ε)
    (hS : ∀ x : ι, ∑ y, euclidKernel γ a B x y ≤ S)
    (p : ℝ≥0) (hp : 2 ≤ p)
    (hforce : ∀ y,
      euclidLp (euclidLaw b V) p (fun z => euclidSite (euclidGrad (V-W) z) y) ≤ ε)
    (x : ι) :
    MemLp (fun z => euclidSite (z.2-z.1) x) (p : ℝ≥0∞) P.measure ∧
      euclidLp P.measure p (fun z => euclidSite (z.2-z.1) x) ≤ S*ε := by
  obtain ⟨hm, hl⟩ := EuclidPairDistance.proof d γ a B b W V H P.noise P.left P.right
    hb P.brownian hW hV hH P.left_solution P.right_solution P.measure P.coupling
    P.stationary p hp x
  have hγ := hW.1
  refine ⟨hm, hl.trans ?_⟩
  calc
    _ ≤ ∑ y, euclidKernel γ a B x y * ε := Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (hforce y) (by unfold euclidKernel; positivity)
    _ ≤ S*ε := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hS x) hε

/-- Response comparison when the source and Hessian envelopes have bounded weighted sums. -/
theorem GibbsPair.response_bound [PseudoMetricSpace ι]
    {γ a B b : ℝ} {W V : EuclidCoords ι d → ℝ} {H J : ι → ι → ℝ}
    (P : GibbsPair b W V) (hb : 0 < b)
    (hW : EuclidPotential W γ) (hV : EuclidPotential V γ)
    (hH : EuclidRange W H a B) (hJ : EuclidRange V J a B)
    (f h : EuclidCoords ι d → EuclidCoords ι d)
    (hf : ∀ c, Bg.HasPolynomialJets (fun z => f z c))
    (hh : ∀ c, Bg.HasPolynomialJets (fun z => h z c))
    (u v : EuclidCoords ι d → EuclidTensor ι d 1) (du dv)
    (hu : EuclidSolves b W (fun z A => f z (A 0)) u du)
    (hv : EuclidSolves b V (fun z A => h z (A 0)) v dv)
    (p : ℝ≥0) (hp : 2 ≤ p) (A : ι → ℝ) (Q : ι → ι → ℝ)
    {S T C ε : ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hQ0 : ∀ y z, 0 ≤ Q y z)
    (hK : ∀ x, ∑ y, euclidKernel γ a B x y * A y ≤ S * A x)
    (hQ : ∀ y, ∑ z, Q y z * A z ≤ T * A y)
    (hsource : ∀ k,
      euclidLp (euclidLaw b W) (2*p) (fun z => euclidSite (f z) k) ≤ C * A k)
    (hdelta : ∀ y, euclidLp P.measure p (fun z => euclidSite (h z.2 - f z.1) y) ≤ ε * A y)
    (hhess : ∀ y z, euclidLp P.measure (2*p) (fun t =>
      euclidHessianBlock V t.2 y z - euclidHessianBlock W t.1 y z) ≤ ε * Q y z)
    (x : ι) :
    let U : EuclidCoords ι d → EuclidCoords ι d := fun z c => u z (fun _ => c)
    let Vv : EuclidCoords ι d → EuclidCoords ι d := fun z c => v z (fun _ => c)
    MemLp (fun z => euclidSite (Vv z.2 - U z.1) x) (p : ℝ≥0∞) P.measure ∧
      euclidLp P.measure p (fun z => euclidSite (Vv z.2 - U z.1) x) ≤
        (S + C * S^2 * T) * ε * A x := by
  obtain ⟨hm, hbound⟩ := EuclidPairResponse.proof d γ a B b W V H J P.noise P.left P.right
    hb P.brownian hW hV hH hJ P.left_solution P.right_solution P.measure P.coupling
    P.stationary f h hf hh u du v dv hu hv p hp x
  let K := euclidKernel (ι := ι) γ a B
  have hγ := hW.1
  have hK0 (y z : ι) : 0 ≤ K y z := by dsimp [K, euclidKernel]; positivity
  let Source (k : ι) := euclidLp (euclidLaw b W) (2*p) (fun z => euclidSite (f z) k)
  have hSource (z : ι) : ∑ k, K z k * Source k ≤ C * S * A z := by
    calc
      _ ≤ ∑ k, K z k * (C * A k) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hsource k) (hK0 _ _)
      _ = C * ∑ k, K z k * A k := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hK z) hC
  let Hess (y z : ι) := euclidLp P.measure (2*p) (fun t =>
    euclidHessianBlock V t.2 y z - euclidHessianBlock W t.1 y z)
  have hHess (y : ι) : ∑ z, Hess y z * ∑ k, K z k * Source k ≤ C * S * ε * T * A y := by
    calc
      _ ≤ ∑ z, (ε * Q y z) * (C * S * A z) := by
        apply Finset.sum_le_sum
        intro z _
        exact mul_le_mul (hhess y z) (hSource z)
          (Finset.sum_nonneg fun _ _ => mul_nonneg (hK0 _ _) ENNReal.toReal_nonneg)
          (mul_nonneg hε (hQ0 _ _))
      _ = (C * S * ε) * ∑ z, Q y z * A z := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ _ := by
        rw [mul_assoc (C * S * ε)]
        exact mul_le_mul_of_nonneg_left (hQ y) (by positivity)
  refine ⟨hm, hbound.trans ?_⟩
  have hfirst : ∑ y, K x y * euclidLp P.measure p (fun z => euclidSite (h z.2 - f z.1) y) ≤
      ε * (S * A x) := by
    calc
      _ ≤ ∑ y, K x y * (ε * A y) :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hdelta y) (hK0 _ _)
      _ = ε * ∑ y, K x y * A y := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hK x) hε
  have hl (y : ι) :
      (∑ z, ∑ k, K x y * K z k * Hess y z * Source k) =
        K x y * ∑ z, Hess y z * ∑ k, K z k * Source k := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hsecond : (∑ y, ∑ z, ∑ k, K x y * K z k * Hess y z * Source k) ≤
      (C * S * ε * T) * (S * A x) := by
    simp_rw [hl]
    calc
      _ ≤ ∑ y, K x y * (C * S * ε * T * A y) :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hHess y) (hK0 _ _)
      _ = (C * S * ε * T) * ∑ y, K x y * A y := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hK x) (by positivity)
  exact (add_le_add hfirst hsecond).trans_eq (by ring)

end

end SigmaModel.ConditionalInverse

