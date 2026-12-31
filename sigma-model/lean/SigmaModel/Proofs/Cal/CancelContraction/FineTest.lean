module

public import SigmaModel.Proofs.Cal.CancelContraction.StepEstimate
public import SigmaModel.Proofs.Cal.CancelContraction.CoupledDerivative

/-!
# Regularity and bounds of one cutoff input, P2:L4932–4956
-/

public section

namespace SigmaModel.CalCancelContraction

open Compact Stiff Cal Bg MeasureTheory

variable {s : Schedule} {hs : s.Valid} {l m : ℕ} {i : Fin (s.J+1)}
  {x : s.LevelSite true i} {ε a C : ℝ} {S : SmoothTests s l} {χ : PassProfile 1 2}

/-- Properties of the masked test used both for transport and comparison at alignment. -/
structure FineTest (hs : s.Valid) (S : SmoothTests s l) (χ : PassProfile 1 2)
    (i : Fin (s.J+1)) (x : s.LevelSite true i) (m : ℕ) (ε a C : ℝ) : Prop where
  remainder : S.derivativeLe hs i x m ε a
  smooth : letI := s.levelNeZero hs true i
    ∀ q, ContDiffAt ℝ 1
    (normalizedExtension (clippedRemainder hs S χ i x m ε)) (ambientConfig q)
  locality : ∀ q v, Set.EqOn q v (ball x m) →
    clippedRemainder hs S χ i x m ε q = clippedRemainder hs S χ i x m ε v
  aligned : ∀ e : Sph s.n, clippedRemainder hs S χ i x m ε (fun _ => e) = 0
  rotate : ∀ R : Amb s.n ≃ₗᵢ[ℝ] Amb s.n, ∀ q,
    clippedRemainder hs S χ i x m ε (rotConfig R q) =
      tensorRot R (clippedRemainder hs S χ i x m ε q)
  size : ∀ q, ‖clippedRemainder hs S χ i x m ε q‖ ≤ 12*m*ε*a
  derivative : letI := s.levelNeZero hs true i
    ∀ q (v : s.LevelSite true i → Amb s.n),
    (∀ z, inner ℝ (q z : Amb s.n) (v z) = 0) →
    ∀ M, 0 ≤ M → (∀ z ∈ ball x m, ‖v z‖ ≤ M) →
    ‖fderiv ℝ (normalizedExtension (clippedRemainder hs S χ i x m ε))
      (ambientConfig q) v‖ ≤ C*a*M

theorem fineTest {i₀ i₁ : Fin (s.J+1)} {mode : Option Bool} {B : ℝ}
    (hreg : S.Regular hs mode i₀ i₁ m ε B) (h₀ : i₀ < i) (h₁ : i ≤ i₁)
    (hε : 0 < ε) (hder : S.derivativeLe hs i x m ε a)
    (hb : letI := s.levelNeZero hs true i
      ∀ q,
      ContDiffAt ℝ 1 (normalizedExtension (clippedRemainder hs S χ i x m ε))
        (ambientConfig q) ∧
      ‖clippedRemainder hs S χ i x m ε q‖ ≤ 12*m*ε*a ∧
      ∀ v : s.LevelSite true i → Amb s.n, (∀ z, inner ℝ (q z : Amb s.n) (v z) = 0) →
        ∀ M, 0 ≤ M → (∀ z ∈ ball x m, ‖v z‖ ≤ M) →
        ‖fderiv ℝ (normalizedExtension (clippedRemainder hs S χ i x m ε))
          (ambientConfig q) v‖ ≤ C*a*M) :
    FineTest hs S χ i x m ε a C :=
  ⟨hder, fun q => (hb q).1, clippedRemainder_local χ hreg h₀ h₁,
    clippedRemainder_aligned χ hreg h₀ h₁, clippedRemainder_rotation χ hreg h₀ h₁ hε,
    fun q => (hb q).2.1, fun q => (hb q).2.2⟩

private theorem normalized_add_readout {X E : Type} [NormedAddCommGroup E] {n : ℕ}
    (F G : Config X n → E) :
    normalizedExtension (fun q => F q + G q) =
      normalizedExtension F + normalizedExtension G := by
  funext v
  simp only [Pi.add_apply]
  unfold normalizedExtension
  split_ifs <;> simp

private theorem normalized_smul_readout {X E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (c : ℝ) (F : Config X n → E) :
    normalizedExtension (fun q => c • F q) = c • normalizedExtension F := by
  funext v
  simp only [Pi.smul_apply]
  unfold normalizedExtension
  split_ifs <;> simp

theorem FineTest.cutoff_smooth (hf : FineTest hs S χ i x m ε a C) (q : Level s true i) :
    letI := s.levelNeZero hs true i
    ContDiffAt ℝ 1 (normalizedExtension (S.cutoff hs χ i x m ε)) (ambientConfig q) := by
  have := s.levelNeZero hs true i
  change ContDiffAt ℝ 1 (normalizedExtension (fun q =>
    S.coeff i x • harmonic l (q x : Amb s.n) + clippedRemainder hs S χ i x m ε q))
    (ambientConfig q)
  rw [normalized_add_readout, normalized_smul_readout]
  exact ((harmonic_readout_contDiffAt (l := l) (by have := hs.1; omega) q x).const_smul
    (S.coeff i x)).add (hf.smooth q)

theorem FineTest.cutoff_deriv (hf : FineTest hs S χ i x m ε a C) (q : Level s true i)
    (v : s.LevelSite true i → Amb s.n) (hv : ∀ z, inner ℝ (q z : Amb s.n) (v z) = 0) :
    letI := s.levelNeZero hs true i
    fderiv ℝ (normalizedExtension (S.cutoff hs χ i x m ε)) (ambientConfig q) v =
      S.coeff i x • fderiv ℝ (harmonic l) (q x : Amb s.n) (v x) +
      fderiv ℝ (normalizedExtension (clippedRemainder hs S χ i x m ε)) (ambientConfig q) v := by
  have := s.levelNeZero hs true i
  change fderiv ℝ (normalizedExtension (fun q => S.coeff i x • harmonic l (q x : Amb s.n) +
    clippedRemainder hs S χ i x m ε q)) (ambientConfig q) v = _
  have hn : 2 ≤ s.n := by have := hs.1; omega
  have hh := ((harmonic_readout_contDiffAt (l := l) hn q x).differentiableAt
    one_ne_zero).hasFDerivAt.const_smul (S.coeff i x)
  have hd := (hh.add ((hf.smooth q).differentiableAt one_ne_zero).hasFDerivAt).fderiv
  rw [normalized_add_readout, normalized_smul_readout, hd, add_apply, smul_apply,
    harmonic_readout_deriv hn q x v hv]

/-- Restoring the harmonic term adds one site velocity to the relative and common
rotation estimate of the clipped remainder. -/
theorem FineTest.cutoff_pointwise (hf : FineTest hs S χ i x m ε a C)
    {CH A k c₀ CR : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C) (hε : 0 < ε) (hk : 0 ≤ k)
    (hCH : 0 ≤ CH) (hc : |S.coeff i x| ≤ c₀)
    (q : Level s true i) (Z : s.LevelSite true i → Amb s.n)
    (hZ : ∀ z, inner ℝ (q z : Amb s.n) (Z z) = 0)
    (hH : ‖fderiv ℝ (harmonic l) (q x : Amb s.n)‖ ≤ CH)
    (M : Amb s.n →L[ℝ] Amb s.n) (Am : s.LevelSite true i → Amb s.n →L[ℝ] Amb s.n)
    (hMx : Am x = M) (hMA : ‖M‖ ≤ A) (hAm : ∀ z, SpinSkew (Am z))
    (hrel : ∀ z, let v := (Am z - M) (q z : Amb s.n)
      inner ℝ (q z : Amb s.n) v = 0 ∧ ‖v‖ ≤ k * siteDist z x)
    (T : s.LevelSite true i → Amb s.n)
    (hT : ∀ b ∈ internalBonds hs i x m, ‖T b.1 - T b.tip‖ ≤ ε/2)
    (hcomm : letI := s.levelNeZero hs true i
      ‖fderiv ℝ (normalizedExtension (clippedRemainder hs S χ i x m ε))
        (ambientConfig q) (fun z => M (q z))‖ ≤ CR*A*(12*m*ε*a))
    (hx : x ∈ ball x m) :
    letI := s.levelNeZero hs true i
    ‖fderiv ℝ (normalizedExtension (S.cutoff hs χ i x m ε)) (ambientConfig q) Z‖ ≤
      a*k + CR*A*(12*m*ε*a) + c₀*CH*A +
        (8*C*a*k*m/ε)*(∑ z ∈ ball x m, ‖(q z : Amb s.n) - T z‖) +
        (C*a+c₀*CH)*(∑ z ∈ ball x m, ‖Z z - Am z (q z)‖) := by
  have := s.levelNeZero hs true i
  let e z := ‖Z z - Am z (q z : Amb s.n)‖
  have hclip := clipped_pointwise_derivative hε ha hC hk q Z hZ T hT M Am hAm hrel
    hf.remainder (hf.derivative q) hcomm
  have hnorm : ‖Z x‖ ≤ e x + A := by
    have h := (M.le_opNorm (q x : Amb s.n)).trans (by
      simpa only [norm_eq_of_mem_sphere (q x), mul_one] using hMA)
    have htri : ‖Z x‖ ≤ ‖Z x - M (q x)‖ + ‖M (q x)‖ := by
      simpa only [sub_zero] using norm_sub_le_norm_sub_add_norm_sub (Z x) (M (q x)) 0
    have he := htri.trans (add_le_add le_rfl h)
    simpa only [e, hMx] using he
  have hsum : e x ≤ ∑ z ∈ ball x m, e z := Finset.single_le_sum (f := e)
    (fun _ _ => norm_nonneg _) hx
  have hc₀ : 0 ≤ c₀ := (abs_nonneg _).trans hc
  have hh : ‖S.coeff i x • fderiv ℝ (harmonic l) (q x : Amb s.n) (Z x)‖ ≤
      c₀*CH*(A + ∑ z ∈ ball x m, e z) := by
    rw [norm_smul, Real.norm_eq_abs]
    have hderiv := ((fderiv ℝ (harmonic l) (q x : Amb s.n)).le_opNorm (Z x)).trans
      (mul_le_mul_of_nonneg_right hH (norm_nonneg (Z x)))
    calc
      _ ≤ c₀*(CH*‖Z x‖) := mul_le_mul hc hderiv (norm_nonneg _) hc₀
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hCH) hc₀
  rw [hf.cutoff_deriv q Z hZ]
  refine (norm_add_le _ _).trans ((add_le_add hh hclip).trans ?_)
  dsimp only [e]
  ring_nf
  rfl

end SigmaModel.CalCancelContraction
