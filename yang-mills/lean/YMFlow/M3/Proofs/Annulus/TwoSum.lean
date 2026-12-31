module

public import YMFlow.M3.Proofs.Annulus.LatSum
public import YMFlow.M3.Proofs.Annulus.Mixed
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# l.annulus, helper: two vertices, the lattice sum and the integral (B:980-988, generic)

Two vertices with the weights `a(s)`, `a'(s')` (absolutely summable against `(1 + |U|)³`, `U` the offsets of their
slots from their centres) and a function `g(x, u, u')` of the separation `x` of the centres and of the offsets, of
class `C³`, vanishing for `‖x‖ > ρ`, with `|g| ≤ B₀` and `‖D³g‖ ≤ B₃`. For every choice of the translates `c(s,s')`:
* with zero moments `Σa = Σa' = 0` (the cubic vertices, l.vertex (i)):
  `|Σ_{s,s'} a a' Σ_{v∈ℤ⁴} g(v + c, U, U') - ∫ D²g(x,0,0)[(0,0,M'),(0,M,0)] dx| ≤ (4(2ρ+3)⁴ + (2ρ)⁴)B₃AA'`
  (`two_sum`), `M = Σ a U`, `M' = Σ a' U'` the first moments: the lattice sums are integrals up to the third
  derivatives (`LatSum`, B:986), the zero moments leave the mixed second difference in the offsets (`Mixed`, B:988), and
  its leading part is bilinear (Step 4 of the paper, at fixed `x`);
* without zero moments (the ghost vertices): the same with `(Σa)(Σa')∫g(x,0,0)dx` and the first derivatives
  (`two_sum0`, B:982 "we keep only its term of degree zero").
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology

namespace YMFlow.M3.Proofs.Annulus

/-! ## Products of two absolutely summable families -/

section Sums

variable {ι₁ ι₂ : Type}

lemma sum_bound {w : ι₁ → ℝ} {w' : ι₂ → ℝ} (hw : Summable w) (hw' : Summable w') (h0 : ∀ s, 0 ≤ w s)
    (h0' : ∀ s, 0 ≤ w' s) {K : ℝ} {F : ι₁ × ι₂ → ℝ} (hF : ∀ p, |F p| ≤ w p.1 * w' p.2 * K) :
    Summable F ∧ |∑' p, F p| ≤ (∑' s, w s) * (∑' s, w' s) * K := by
  have n1 : Summable fun s => ‖w s‖ := hw.congr fun s => (Real.norm_of_nonneg (h0 s)).symm
  have n2 : Summable fun s => ‖w' s‖ := hw'.congr fun s => (Real.norm_of_nonneg (h0' s)).symm
  have hp : Summable fun p : ι₁ × ι₂ => w p.1 * w' p.2 := summable_mul_of_summable_norm n1 n2
  have hK : Summable fun p : ι₁ × ι₂ => w p.1 * w' p.2 * K := hp.mul_right K
  have hS : Summable F := Summable.of_norm_bounded hK fun p => by rw [Real.norm_eq_abs]; exact hF p
  refine ⟨hS, ?_⟩
  calc |∑' p, F p| ≤ ∑' p, |F p| := by
        rw [← Real.norm_eq_abs]; exact norm_tsum_le_tsum_norm (hS.norm.congr fun p => Real.norm_eq_abs _)
    _ ≤ ∑' p : ι₁ × ι₂, w p.1 * w' p.2 * K :=
        Summable.tsum_le_tsum hF (hS.abs) hK
    _ = (∑' s, w s) * (∑' s, w' s) * K := by
        rw [tsum_mul_right, tsum_mul_tsum_of_summable_norm n1 n2]

end Sums

section Gen

variable {E₁ E₂ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- The space of the separation of the centres and of the offsets of the two vertices. -/
abbrev Sp (E₁ E₂ : Type) [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] :
    Type := (Dir → ℝ) × E₁ × E₂

/-- `(s, s') ↦ (0, s u, s' u')`. -/
def offL (u : E₁) (u' : E₂) : ℝ × ℝ →L[ℝ] Sp E₁ E₂ :=
  (0 : ℝ × ℝ →L[ℝ] Dir → ℝ).prod
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight u).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight u'))

lemma offL_apply (u : E₁) (u' : E₂) (z : ℝ × ℝ) : offL u u' z = (0, z.1 • u, z.2 • u') := rfl

lemma norm_offL_le (u : E₁) (u' : E₂) : ‖offL u u'‖ ≤ ‖u‖ + ‖u'‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  rw [offL_apply]
  have h1 : ‖z.1‖ ≤ ‖z‖ := norm_fst_le z
  have h2 : ‖z.2‖ ≤ ‖z‖ := norm_snd_le z
  refine (norm_prod_le_iff.2 ⟨by simp; positivity, norm_prod_le_iff.2 ⟨?_, ?_⟩⟩)
  · rw [norm_smul]
    nlinarith [norm_nonneg u, norm_nonneg u', norm_nonneg z.1, norm_nonneg z]
  · rw [norm_smul]
    nlinarith [norm_nonneg u, norm_nonneg u', norm_nonneg z.2, norm_nonneg z]

/-- The leading term of the mixed second difference: `D²g(x,0,0)[(0,0,u'),(0,u,0)]`. -/
def lead (g : Sp E₁ E₂ → ℝ) (x : Dir → ℝ) (u : E₁) (u' : E₂) : ℝ :=
  iteratedFDeriv ℝ 2 g (x, 0, 0) ![((0 : Dir → ℝ), (0 : E₁), u'), ((0 : Dir → ℝ), u, (0 : E₂))]

variable {g : Sp E₁ E₂ → ℝ}

/-- The third derivative along a line. -/
lemma iteratedDeriv_line (hg : ContDiff ℝ 3 g) (p v : Sp E₁ E₂) (s : ℝ) :
    iteratedDeriv 3 (fun s : ℝ => g (p + s • v)) s = iteratedFDeriv ℝ 3 g (p + s • v) (fun _ => v) := by
  have e : (fun s : ℝ => g (p + s • v)) =
      (fun z => g (z + p)) ∘ ((ContinuousLinearMap.id ℝ ℝ).smulRight v) := by
    funext s; simp [add_comm]
  have hgp : ContDiff ℝ 3 (fun z => g (z + p)) := hg.comp (contDiff_id.add contDiff_const)
  rw [iteratedDeriv_eq_iteratedFDeriv, e, ContinuousLinearMap.iteratedFDeriv_comp_right _ hgp s le_rfl,
    iteratedFDeriv_comp_add_right]
  simp [add_comm]

lemma abs_iteratedDeriv_line_le (hg : ContDiff ℝ 3 g) {B₃ : ℝ}
    (hB3 : ∀ p, ‖iteratedFDeriv ℝ 3 g p‖ ≤ B₃) (p v : Sp E₁ E₂) (s : ℝ) :
    |iteratedDeriv 3 (fun s : ℝ => g (p + s • v)) s| ≤ B₃ * ‖v‖ ^ 3 := by
  rw [iteratedDeriv_line hg, ← Real.norm_eq_abs]
  refine ((iteratedFDeriv ℝ 3 g (p + s • v)).le_opNorm _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right (hB3 _) (by positivity)

/-- The lattice sum of one pair of configurations (`latSum_le`). -/
lemma latSum_pair (hg : ContDiff ℝ 3 g) {ρ B₃ : ℝ} (hρ : 0 ≤ ρ) (hsupp : ∀ p : Sp E₁ E₂, ρ < ‖p.1‖ → g p = 0)
    (hB3 : ∀ p, ‖iteratedFDeriv ℝ 3 g p‖ ≤ B₃) (u : E₁) (u' : E₂) (c : Dir → ℝ) :
    |∑' v : Pt ℤ, g (ptR v + c, u, u') - ∫ x, g (x, u, u')| ≤ 4 * ((2 * ρ + 3) ^ 4 * B₃) := by
  have hf : ContDiff ℝ 3 (fun x : Dir → ℝ => g (x, u, u')) := hg.comp (contDiff_id.prodMk contDiff_const)
  refine latSum_le hf (fun y hy => hsupp _ hy) hρ (fun y j s => ?_) c
  have e : (fun s : ℝ => g (y + s • eR j, u, u')) =
      fun s : ℝ => g ((y, u, u') + s • ((eR j, 0, 0) : Sp E₁ E₂)) := by
    funext s; simp
  rw [e]
  have h1 : ‖((eR j, 0, 0) : Sp E₁ E₂)‖ = 1 := by
    rw [Prod.norm_def, Prod.norm_def]
    simp [eR, Pi.norm_single]
  have := abs_iteratedDeriv_line_le hg hB3 (y, u, u') ((eR j, 0, 0) : Sp E₁ E₂) s
  rwa [h1, one_pow, mul_one] at this

/-- The mixed second difference at fixed `x` (`mixed_diff`). -/
lemma mixed_pair (hg : ContDiff ℝ 3 g) {B₃ : ℝ} (hB3 : ∀ p, ‖iteratedFDeriv ℝ 3 g p‖ ≤ B₃) (x : Dir → ℝ)
    (u : E₁) (u' : E₂) :
    |g (x, u, u') - g (x, 0, u') - g (x, u, 0) + g (x, 0, 0) - lead g x u u'| ≤ B₃ * (‖u‖ + ‖u'‖) ^ 3 := by
  set P : Sp E₁ E₂ := (x, 0, 0)
  set G : ℝ × ℝ → ℝ := (fun w => g (w + P)) ∘ offL u u'
  have hgP : ContDiff ℝ 3 (fun w => g (w + P)) := hg.comp (contDiff_id.add contDiff_const)
  have hG : ContDiff ℝ 3 G := hgP.comp (offL u u').contDiff
  have hD : ∀ z, iteratedFDeriv ℝ 3 G z =
      (iteratedFDeriv ℝ 3 g (offL u u' z + P)).compContinuousLinearMap fun _ => offL u u' := fun z => by
    rw [ContinuousLinearMap.iteratedFDeriv_comp_right _ hgP z le_rfl, iteratedFDeriv_comp_add_right]
  have hM : ∀ z ∈ sq01, ‖iteratedFDeriv ℝ 3 G z‖ ≤ B₃ * (‖u‖ + ‖u'‖) ^ 3 := fun z _ => by
    rw [hD]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul (hB3 _) (pow_le_pow_left₀ (norm_nonneg _) (norm_offL_le u u') 3) (by positivity)
      ((norm_nonneg _).trans (hB3 0))
  have h := mixed_diff hG hM
  have e2 : mixQ G 0 = lead g x u u' := by
    rw [mixQ, show G = (fun w => g (w + P)) ∘ offL u u' from rfl,
      ContinuousLinearMap.iteratedFDeriv_comp_right _ hgP 0 (by norm_num), iteratedFDeriv_comp_add_right]
    simp only [map_zero, zero_add, ContinuousMultilinearMap.compContinuousLinearMap_apply]
    unfold lead
    congr 1
    funext i; fin_cases i <;> simp [offL_apply]
  have e3 : ∀ a b : ℝ, G (a, b) = g (x, a • u, b • u') := fun a b => by
    simp [G, offL_apply, P]
  rw [e2, e3, e3, e3, e3] at h
  simpa using h


/-! ## The leading term is bilinear -/

/-- `u ↦ lead g x u u'` as a continuous linear map. -/
def leadL1 (g : Sp E₁ E₂ → ℝ) (x : Dir → ℝ) (u' : E₂) : E₁ →L[ℝ] ℝ :=
  ((iteratedFDeriv ℝ 2 g (x, 0, 0)).toContinuousLinearMap ![((0 : Dir → ℝ), (0 : E₁), u'), 0] 1).comp
    ((ContinuousLinearMap.inr ℝ (Dir → ℝ) (E₁ × E₂)).comp (ContinuousLinearMap.inl ℝ E₁ E₂))

/-- `u' ↦ lead g x u u'` as a continuous linear map. -/
def leadL2 (g : Sp E₁ E₂ → ℝ) (x : Dir → ℝ) (u : E₁) : E₂ →L[ℝ] ℝ :=
  ((iteratedFDeriv ℝ 2 g (x, 0, 0)).toContinuousLinearMap ![0, ((0 : Dir → ℝ), u, (0 : E₂))] 0).comp
    ((ContinuousLinearMap.inr ℝ (Dir → ℝ) (E₁ × E₂)).comp (ContinuousLinearMap.inr ℝ E₁ E₂))

lemma lead_eq1 (x : Dir → ℝ) (u : E₁) (u' : E₂) : lead g x u u' = leadL1 g x u' u := by
  simp only [leadL1, ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.toContinuousLinearMap_apply, lead]
  congr 1; funext i; fin_cases i <;> rfl

lemma lead_eq2 (x : Dir → ℝ) (u : E₁) (u' : E₂) : lead g x u u' = leadL2 g x u u' := by
  simp only [leadL2, ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.toContinuousLinearMap_apply, lead]
  congr 1; funext i; fin_cases i <;> rfl

lemma abs_lead_le (x : Dir → ℝ) (u : E₁) (u' : E₂) :
    |lead g x u u'| ≤ ‖iteratedFDeriv ℝ 2 g (x, 0, 0)‖ * (‖u‖ * ‖u'‖) := by
  rw [lead, ← Real.norm_eq_abs]
  refine ((iteratedFDeriv ℝ 2 g (x, 0, 0)).le_opNorm _).trans (le_of_eq ?_)
  simp [Fin.prod_univ_two, Prod.norm_def, mul_comm]

lemma one_add_pow_mul {r r' : ℝ} (h : 0 ≤ r) (h' : 0 ≤ r') : r * r' ≤ (1 + r) ^ 3 * (1 + r') ^ 3 := by
  have a1 : r ≤ (1 + r) ^ 3 := by nlinarith [sq_nonneg r, pow_nonneg h 3]
  have a2 : r' ≤ (1 + r') ^ 3 := by nlinarith [sq_nonneg r', pow_nonneg h' 3]
  exact mul_le_mul a1 a2 h' (by positivity)

lemma sum3_le {r r' : ℝ} (h : 0 ≤ r) (h' : 0 ≤ r') : (r + r') ^ 3 ≤ (1 + r) ^ 3 * (1 + r') ^ 3 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) 3

section Moments

variable [CompleteSpace E₁] [CompleteSpace E₂] {ι₁ ι₂ : Type} {a : ι₁ → ℝ} {a' : ι₂ → ℝ} {U : ι₁ → E₁}
  {U' : ι₂ → E₂}

omit [NormedSpace ℝ E₁] [CompleteSpace E₁] in
lemma summable_w (ha : Summable fun s => |a s| * (1 + ‖U s‖) ^ 3) : Summable fun s => |a s| :=
  Summable.of_nonneg_of_le (fun s => abs_nonneg _) (fun s => le_mul_of_one_le_right (abs_nonneg _)
    (one_le_pow₀ (by linarith [norm_nonneg (U s)]))) ha

lemma summable_smul (ha : Summable fun s => |a s| * (1 + ‖U s‖) ^ 3) : Summable fun s => a s • U s := by
  refine Summable.of_norm_bounded ha fun s => ?_
  rw [norm_smul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  nlinarith [norm_nonneg (U s), sq_nonneg (‖U s‖), pow_nonneg (norm_nonneg (U s)) 3]

omit [NormedSpace ℝ E₁] [CompleteSpace E₁] in
lemma abs_le_w (s : ι₁) : |a s| ≤ |a s| * (1 + ‖U s‖) ^ 3 :=
  le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ (by linarith [norm_nonneg (U s)]))

/-- The sum of the leading terms is the leading term at the first moments. -/
lemma lead_tsum (ha : Summable fun s => |a s| * (1 + ‖U s‖) ^ 3)
    (ha' : Summable fun s => |a' s| * (1 + ‖U' s‖) ^ 3) (x : Dir → ℝ) :
    lead g x (∑' s, a s • U s) (∑' s, a' s • U' s) =
      ∑' p : ι₁ × ι₂, a p.1 * a' p.2 * lead g x (U p.1) (U' p.2) := by
  have hS := (sum_bound ha ha' (fun s => by positivity) (fun s => by positivity)
    (K := ‖iteratedFDeriv ℝ 2 g (x, 0, 0)‖) (F := fun p : ι₁ × ι₂ => a p.1 * a' p.2 * lead g x (U p.1) (U' p.2))
    fun p => by
      rw [abs_mul, abs_mul]
      have h1 := abs_lead_le (g := g) x (U p.1) (U' p.2)
      have h2 := one_add_pow_mul (norm_nonneg (U p.1)) (norm_nonneg (U' p.2))
      have : |lead g x (U p.1) (U' p.2)| ≤ ‖iteratedFDeriv ℝ 2 g (x, 0, 0)‖ *
          ((1 + ‖U p.1‖) ^ 3 * (1 + ‖U' p.2‖) ^ 3) := h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
      calc |a p.1| * |a' p.2| * |lead g x (U p.1) (U' p.2)|
          ≤ |a p.1| * |a' p.2| * (‖iteratedFDeriv ℝ 2 g (x, 0, 0)‖ *
            ((1 + ‖U p.1‖) ^ 3 * (1 + ‖U' p.2‖) ^ 3)) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = |a p.1| * (1 + ‖U p.1‖) ^ 3 * (|a' p.2| * (1 + ‖U' p.2‖) ^ 3) *
            ‖iteratedFDeriv ℝ 2 g (x, 0, 0)‖ := by ring).1
  rw [hS.tsum_prod, lead_eq1, ContinuousLinearMap.map_tsum _ (summable_smul ha)]
  refine tsum_congr fun s => ?_
  rw [map_smul, ← lead_eq1, lead_eq2, ContinuousLinearMap.map_tsum _ (summable_smul ha'), smul_eq_mul,
    ← tsum_mul_left]
  refine tsum_congr fun s' => ?_
  rw [map_smul, ← lead_eq2, smul_eq_mul]; ring

omit [CompleteSpace E₁] [CompleteSpace E₂] in
/-- The zero moments: `Σ a a' g(x,U,U') = Σ a a' (g(x,U,U') - g(x,0,U') - g(x,U,0) + g(x,0,0))`. -/
lemma tsum_zero_moments {B₀ : ℝ} (hB0 : ∀ p, |g p| ≤ B₀) (ha : Summable fun s => |a s| * (1 + ‖U s‖) ^ 3)
    (ha' : Summable fun s => |a' s| * (1 + ‖U' s‖) ^ 3) (h0 : ∑' s, a s = 0) (h0' : ∑' s, a' s = 0)
    (x : Dir → ℝ) :
    ∑' p : ι₁ × ι₂, a p.1 * a' p.2 * g (x, U p.1, U' p.2) =
      ∑' p : ι₁ × ι₂, a p.1 * a' p.2 *
        (g (x, U p.1, U' p.2) - g (x, 0, U' p.2) - g (x, U p.1, 0) + g (x, 0, 0)) := by
  have w1 := summable_w ha
  have w2 := summable_w ha'
  have n1 : Summable fun s => ‖a s‖ := w1.congr fun s => (Real.norm_eq_abs _).symm
  have n2 : Summable fun s => ‖a' s‖ := w2.congr fun s => (Real.norm_eq_abs _).symm
  have sm : ∀ F : ι₁ × ι₂ → Sp E₁ E₂, Summable fun p : ι₁ × ι₂ => a p.1 * a' p.2 * g (F p) := fun F =>
    (sum_bound w1 w2 (fun s => abs_nonneg _) (fun s => abs_nonneg _) (K := B₀) (F := fun p => a p.1 * a' p.2 * g (F p))
      fun p => by rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_left (hB0 _) (by positivity)).1
  have z1 : ∑' p : ι₁ × ι₂, a p.1 * a' p.2 * g (x, 0, U' p.2) = 0 := by
    have hn : Summable fun s => ‖a' s * g (x, 0, U' s)‖ := Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun s => by rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
                   exact mul_le_mul_of_nonneg_left (hB0 _) (abs_nonneg _)) (w2.mul_right B₀)
    rw [show (fun p : ι₁ × ι₂ => a p.1 * a' p.2 * g (x, 0, U' p.2)) =
      fun p => a p.1 * (a' p.2 * g (x, 0, U' p.2)) from funext fun p => by ring,
      ← tsum_mul_tsum_of_summable_norm n1 hn, h0, zero_mul]
  have z2 : ∑' p : ι₁ × ι₂, a p.1 * a' p.2 * g (x, U p.1, 0) = 0 := by
    have hn : Summable fun s => ‖a s * g (x, U s, 0)‖ := Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun s => by rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
                   exact mul_le_mul_of_nonneg_left (hB0 _) (abs_nonneg _)) (w1.mul_right B₀)
    rw [show (fun p : ι₁ × ι₂ => a p.1 * a' p.2 * g (x, U p.1, 0)) =
      fun p => a p.1 * g (x, U p.1, 0) * a' p.2 from funext fun p => by ring,
      ← tsum_mul_tsum_of_summable_norm hn n2, h0', mul_zero]
  have z3 : ∑' p : ι₁ × ι₂, a p.1 * a' p.2 * g (x, 0, 0) = 0 := by
    rw [tsum_mul_right, ← tsum_mul_tsum_of_summable_norm n1 n2, h0, zero_mul, zero_mul]
  have e : ∀ p : ι₁ × ι₂, a p.1 * a' p.2 *
      (g (x, U p.1, U' p.2) - g (x, 0, U' p.2) - g (x, U p.1, 0) + g (x, 0, 0)) =
      a p.1 * a' p.2 * g (x, U p.1, U' p.2) - a p.1 * a' p.2 * g (x, 0, U' p.2) -
        a p.1 * a' p.2 * g (x, U p.1, 0) + a p.1 * a' p.2 * g (x, 0, 0) := fun p => by ring
  simp_rw [e]
  rw [Summable.tsum_add (((sm _).sub (sm fun p => (x, 0, U' p.2))).sub (sm fun p => (x, U p.1, 0)))
    (sm fun _ => (x, 0, 0)), Summable.tsum_sub ((sm _).sub (sm fun p => (x, 0, U' p.2))) (sm fun p => (x, U p.1, 0)),
    Summable.tsum_sub (sm _) (sm fun p => (x, 0, U' p.2)), z1, z2, z3]
  ring

end Moments

/-! ## Integrals over the ball of radius `ρ` -/

lemma int_bound {f : (Dir → ℝ) → ℝ} {ρ B : ℝ} (hρ : 0 ≤ ρ) (hs : ∀ x, ρ < ‖x‖ → f x = 0)
    (hB : ∀ x, |f x| ≤ B) : |∫ x, f x| ≤ (2 * ρ) ^ 4 * B := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.closedBall (0 : Dir → ℝ) ρ)
    fun x hx => hs x (by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hx)]
  have hv : volume (Metric.closedBall (0 : Dir → ℝ) ρ) = ENNReal.ofReal ((2 * ρ) ^ 4) := by
    rw [Real.volume_pi_closedBall _ hρ]; simp
  have := norm_setIntegral_le_of_norm_le_const (s := Metric.closedBall (0 : Dir → ℝ) ρ) (μ := volume)
    (by rw [hv]; exact ENNReal.ofReal_lt_top) (C := B) (f := f) fun x _ => by
      rw [Real.norm_eq_abs]; exact hB x
  rw [Real.norm_eq_abs, Measure.real, hv, ENNReal.toReal_ofReal (by positivity)] at this
  linarith

lemma integrable_of_supp {f : (Dir → ℝ) → ℝ} {ρ : ℝ} (hc : Continuous f) (hs : ∀ x, ρ < ‖x‖ → f x = 0) :
    Integrable f :=
  hc.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall (0 : Dir → ℝ) ρ)
    fun x hx => hs x (by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hx))

lemma lead_supp {ρ : ℝ} (hsupp : ∀ p : Sp E₁ E₂, ρ < ‖p.1‖ → g p = 0) {x : Dir → ℝ}
    (hx : ρ < ‖x‖) (u : E₁) (u' : E₂) : lead g x u u' = 0 := by
  have hO : IsOpen {p : Sp E₁ E₂ | ρ < ‖p.1‖} := isOpen_lt continuous_const (continuous_norm.comp continuous_fst)
  have he : g =ᶠ[𝓝 ((x, 0, 0) : Sp E₁ E₂)] fun _ => 0 :=
    Filter.eventually_of_mem (hO.mem_nhds (by exact hx)) fun p hp => hsupp p hp
  have h2 := (he.iteratedFDeriv ℝ 2).eq_of_nhds
  rw [lead, h2, iteratedFDeriv_fun_zero]
  rfl

lemma cont_lead (hg : ContDiff ℝ 3 g) (u : E₁) (u' : E₂) : Continuous fun x => lead g x u u' :=
  (continuous_eval_const _).comp
    ((hg.continuous_iteratedFDeriv (by norm_num)).comp (continuous_id.prodMk continuous_const))

/-! ## Two vertices with zero moments -/

variable [CompleteSpace E₁] [CompleteSpace E₂] {ι₁ ι₂ : Type} [Countable ι₁] [Countable ι₂] {a : ι₁ → ℝ}
  {a' : ι₂ → ℝ} {U : ι₁ → E₁} {U' : ι₂ → E₂}

omit [CompleteSpace E₁] [CompleteSpace E₂] in
/-- The lattice sums over the separation, summed against the vertex weights, and the integral of the sum. -/
theorem lat_int (hg : ContDiff ℝ 3 g) {ρ B₀ B₃ : ℝ} (hρ : 0 ≤ ρ)
    (hsupp : ∀ p : Sp E₁ E₂, ρ < ‖p.1‖ → g p = 0) (hB0 : ∀ p, |g p| ≤ B₀)
    (hB3 : ∀ p, ‖iteratedFDeriv ℝ 3 g p‖ ≤ B₃)
    (ha : Summable fun s => |a s| * (1 + ‖U s‖) ^ 3) (ha' : Summable fun s => |a' s| * (1 + ‖U' s‖) ^ 3)
    (c : ι₁ → ι₂ → Dir → ℝ) :
    Summable (fun p : ι₁ × ι₂ => a p.1 * a' p.2 * ∑' v : Pt ℤ, g (ptR v + c p.1 p.2, U p.1, U' p.2)) ∧
    |∑' p : ι₁ × ι₂, a p.1 * a' p.2 * ∑' v : Pt ℤ, g (ptR v + c p.1 p.2, U p.1, U' p.2) - ∫ x, ∑' p : ι₁ × ι₂, a p.1 * a' p.2 * g (x, U p.1, U' p.2)| ≤
      (∑' s, |a s| * (1 + ‖U s‖) ^ 3) * (∑' s, |a' s| * (1 + ‖U' s‖) ^ 3) * (4 * ((2 * ρ + 3) ^ 4 * B₃)) := by
  set w := fun s => |a s| * (1 + ‖U s‖) ^ 3
  set w' := fun s => |a' s| * (1 + ‖U' s‖) ^ 3
  have hw : ∀ s, 0 ≤ w s := fun s => by positivity
  have hw' : ∀ s, 0 ≤ w' s := fun s => by positivity
  have hB3n : 0 ≤ B₃ := (norm_nonneg _).trans (hB3 0)
  set L : ι₁ × ι₂ → ℝ := fun p => ∑' v : Pt ℤ, g (ptR v + c p.1 p.2, U p.1, U' p.2)
  set I : ι₁ × ι₂ → ℝ := fun p => ∫ x, g (x, U p.1, U' p.2)
  have hLI : ∀ p, |L p - I p| ≤ 4 * ((2 * ρ + 3) ^ 4 * B₃) := fun p =>
    latSum_pair hg hρ hsupp hB3 (U p.1) (U' p.2) (c p.1 p.2)
  have hI : ∀ p, |I p| ≤ (2 * ρ) ^ 4 * B₀ := fun p => int_bound hρ (fun x hx => hsupp _ hx) fun x => hB0 _
  have hww : ∀ p : ι₁ × ι₂, |a p.1| * |a' p.2| ≤ w p.1 * w' p.2 := fun p =>
    mul_le_mul (abs_le_w p.1) (abs_le_w p.2) (abs_nonneg _) (hw _)
  have hpw : Summable fun p : ι₁ × ι₂ => w p.1 * w' p.2 :=
    summable_mul_of_summable_norm (ha.abs.congr fun s => (Real.norm_eq_abs _).symm)
      (ha'.abs.congr fun s => (Real.norm_eq_abs _).symm)
  have bnd : ∀ (F : ι₁ × ι₂ → ℝ) (K : ℝ), 0 ≤ K → (∀ p, |F p| ≤ K) →
      Summable (fun p : ι₁ × ι₂ => a p.1 * a' p.2 * F p) ∧
        |∑' p : ι₁ × ι₂, a p.1 * a' p.2 * F p| ≤ (∑' s, w s) * (∑' s, w' s) * K := fun F K hK hF =>
    sum_bound ha ha' hw hw' fun p => by
      rw [abs_mul, abs_mul]
      exact (mul_le_mul_of_nonneg_left (hF p) (by positivity)).trans (mul_le_mul_of_nonneg_right (hww p) hK)
  have hB0n : 0 ≤ B₀ := (abs_nonneg _).trans (hB0 0)
  have hL : ∀ p, |L p| ≤ 4 * ((2 * ρ + 3) ^ 4 * B₃) + (2 * ρ) ^ 4 * B₀ := fun p => by
    have := abs_sub_abs_le_abs_sub (L p) (I p)
    linarith [hLI p, hI p]
  obtain ⟨sL, -⟩ := bnd L _ (by positivity) hL
  obtain ⟨sI, -⟩ := bnd I _ (by positivity) hI
  refine ⟨sL, ?_⟩
  -- the lattice sums and the integrals
  have e1 : |∑' p : ι₁ × ι₂, a p.1 * a' p.2 * L p - ∑' p : ι₁ × ι₂, a p.1 * a' p.2 * I p| ≤
      (∑' s, w s) * (∑' s, w' s) * (4 * ((2 * ρ + 3) ^ 4 * B₃)) := by
    rw [← Summable.tsum_sub sL sI]
    have := (bnd (fun p => L p - I p) _ (by positivity) hLI).2
    simpa only [mul_sub] using this
  -- the sum of the integrals is the integral of the sum
  set φ : (Dir → ℝ) → ℝ := fun x => ∑' p : ι₁ × ι₂, a p.1 * a' p.2 * g (x, U p.1, U' p.2)
  have hcF : ∀ p : ι₁ × ι₂, Continuous fun x => a p.1 * a' p.2 * g (x, U p.1, U' p.2) := fun p =>
    continuous_const.mul (hg.continuous.comp (continuous_id.prodMk continuous_const))
  have hsF : ∀ (p : ι₁ × ι₂) x, ρ < ‖x‖ → a p.1 * a' p.2 * g (x, U p.1, U' p.2) = 0 := fun p x hx => by
    rw [hsupp (x, U p.1, U' p.2) hx, mul_zero]
  have e2 : ∑' p : ι₁ × ι₂, a p.1 * a' p.2 * I p = ∫ x, φ x := by
    have hint : ∀ p : ι₁ × ι₂, Integrable fun x => a p.1 * a' p.2 * g (x, U p.1, U' p.2) := fun p =>
      integrable_of_supp (hcF p) (hsF p)
    have hsum : Summable fun p : ι₁ × ι₂ => ∫ x, ‖a p.1 * a' p.2 * g (x, U p.1, U' p.2)‖ := by
      refine Summable.of_nonneg_of_le (fun p => integral_nonneg fun x => norm_nonneg _) (fun p => ?_)
        (hpw.mul_right ((2 * ρ) ^ 4 * B₀))
      have h := int_bound (f := fun x => ‖a p.1 * a' p.2 * g (x, U p.1, U' p.2)‖) hρ
        (fun x hx => by rw [hsF p x hx, norm_zero]) (B := w p.1 * w' p.2 * B₀) fun x => by
          rw [abs_norm, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
          exact mul_le_mul (hww p) (hB0 _) (abs_nonneg _) (by positivity)
      calc ∫ x, ‖a p.1 * a' p.2 * g (x, U p.1, U' p.2)‖ ≤ |∫ x, ‖a p.1 * a' p.2 * g (x, U p.1, U' p.2)‖| :=
            le_abs_self _
        _ ≤ (2 * ρ) ^ 4 * (w p.1 * w' p.2 * B₀) := h
        _ = w p.1 * w' p.2 * ((2 * ρ) ^ 4 * B₀) := by ring
    rw [← integral_tsum_of_summable_integral_norm hint hsum]
    exact tsum_congr fun p => (integral_const_mul _ _).symm
  rw [← e2]; exact e1

/-- **Two vertices with zero moments** (B:980-988): the lattice sums over the separation, summed against the vertex
weights, are the integral of the leading term at the first moments, up to `(4(2ρ+3)⁴ + (2ρ)⁴)B₃AA'`. -/
theorem two_sum (hg : ContDiff ℝ 3 g) {ρ B₀ B₃ : ℝ} (hρ : 0 ≤ ρ)
    (hsupp : ∀ p : Sp E₁ E₂, ρ < ‖p.1‖ → g p = 0) (hB0 : ∀ p, |g p| ≤ B₀)
    (hB3 : ∀ p, ‖iteratedFDeriv ℝ 3 g p‖ ≤ B₃)
    (ha : Summable fun s => |a s| * (1 + ‖U s‖) ^ 3) (ha' : Summable fun s => |a' s| * (1 + ‖U' s‖) ^ 3)
    (h0 : ∑' s, a s = 0) (h0' : ∑' s, a' s = 0) (c : ι₁ → ι₂ → Dir → ℝ) :
    Summable (fun p : ι₁ × ι₂ => a p.1 * a' p.2 * ∑' v : Pt ℤ, g (ptR v + c p.1 p.2, U p.1, U' p.2)) ∧
    |∑' p : ι₁ × ι₂, a p.1 * a' p.2 * ∑' v : Pt ℤ, g (ptR v + c p.1 p.2, U p.1, U' p.2) -
        ∫ x, lead g x (∑' s, a s • U s) (∑' s, a' s • U' s)| ≤
      (4 * (2 * ρ + 3) ^ 4 + (2 * ρ) ^ 4) * B₃ * (∑' s, |a s| * (1 + ‖U s‖) ^ 3) *
        (∑' s, |a' s| * (1 + ‖U' s‖) ^ 3) := by
  set w := fun s => |a s| * (1 + ‖U s‖) ^ 3
  set w' := fun s => |a' s| * (1 + ‖U' s‖) ^ 3
  have hw : ∀ s, 0 ≤ w s := fun s => by positivity
  have hw' : ∀ s, 0 ≤ w' s := fun s => by positivity
  have hB3n : 0 ≤ B₃ := (norm_nonneg _).trans (hB3 0)
  have hB0n : 0 ≤ B₀ := (abs_nonneg _).trans (hB0 0)
  have hww : ∀ p : ι₁ × ι₂, |a p.1| * |a' p.2| ≤ w p.1 * w' p.2 := fun p =>
    mul_le_mul (abs_le_w p.1) (abs_le_w p.2) (abs_nonneg _) (hw _)
  have hpw : Summable fun p : ι₁ × ι₂ => w p.1 * w' p.2 :=
    summable_mul_of_summable_norm (ha.abs.congr fun s => (Real.norm_eq_abs _).symm)
      (ha'.abs.congr fun s => (Real.norm_eq_abs _).symm)
  obtain ⟨sL, hLat⟩ := lat_int hg hρ hsupp hB0 hB3 ha ha' c
  refine ⟨sL, ?_⟩
  set φ : (Dir → ℝ) → ℝ := fun x => ∑' p : ι₁ × ι₂, a p.1 * a' p.2 * g (x, U p.1, U' p.2)
  have hcF : ∀ p : ι₁ × ι₂, Continuous fun x => a p.1 * a' p.2 * g (x, U p.1, U' p.2) := fun p =>
    continuous_const.mul (hg.continuous.comp (continuous_id.prodMk continuous_const))
  have hsF : ∀ (p : ι₁ × ι₂) x, ρ < ‖x‖ → a p.1 * a' p.2 * g (x, U p.1, U' p.2) = 0 := fun p x hx => by
    rw [hsupp (x, U p.1, U' p.2) hx, mul_zero]
  have hφs : ∀ x, ρ < ‖x‖ → φ x = 0 := fun x hx => by
    simp only [φ]; rw [tsum_congr fun p => hsF p x hx, tsum_zero]
  have hφc : Continuous φ := continuous_tsum hcF (hpw.mul_right B₀) fun p x => by
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul (hww p) (hB0 _) (abs_nonneg _) (by positivity)
  set ψ : (Dir → ℝ) → ℝ := fun x => lead g x (∑' s, a s • U s) (∑' s, a' s • U' s)
  -- at fixed `x`: the zero moments and the mixed difference
  have e3 : ∀ x, |φ x - ψ x| ≤ (∑' s, w s) * (∑' s, w' s) * B₃ := fun x => by
    have hD : ∀ p : ι₁ × ι₂, |a p.1 * a' p.2 * ((g (x, U p.1, U' p.2) - g (x, 0, U' p.2) - g (x, U p.1, 0) +
        g (x, 0, 0)) - lead g x (U p.1) (U' p.2))| ≤ w p.1 * w' p.2 * B₃ := fun p => by
      rw [abs_mul, abs_mul]
      have h1 := mixed_pair hg hB3 x (U p.1) (U' p.2)
      have h2 := sum3_le (norm_nonneg (U p.1)) (norm_nonneg (U' p.2))
      calc |a p.1| * |a' p.2| * |g (x, U p.1, U' p.2) - g (x, 0, U' p.2) - g (x, U p.1, 0) + g (x, 0, 0) -
            lead g x (U p.1) (U' p.2)| ≤ |a p.1| * |a' p.2| * (B₃ * ((1 + ‖U p.1‖) ^ 3 * (1 + ‖U' p.2‖) ^ 3)) :=
            mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hB3n)) (by positivity)
        _ = w p.1 * w' p.2 * B₃ := by simp only [w, w']; ring
    obtain ⟨sD, bD⟩ := sum_bound ha ha' hw hw' hD
    obtain ⟨sl, -⟩ := sum_bound ha ha' hw hw' (K := ‖iteratedFDeriv ℝ 2 g (x, 0, 0)‖)
      (F := fun p : ι₁ × ι₂ => a p.1 * a' p.2 * lead g x (U p.1) (U' p.2)) fun p => by
        rw [abs_mul, abs_mul]
        calc |a p.1| * |a' p.2| * |lead g x (U p.1) (U' p.2)| ≤ |a p.1| * |a' p.2| *
              (‖iteratedFDeriv ℝ 2 g (x, 0, 0)‖ * ((1 + ‖U p.1‖) ^ 3 * (1 + ‖U' p.2‖) ^ 3)) :=
              mul_le_mul_of_nonneg_left ((abs_lead_le x _ _).trans (mul_le_mul_of_nonneg_left
                (one_add_pow_mul (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))) (by positivity)
          _ = w p.1 * w' p.2 * ‖iteratedFDeriv ℝ 2 g (x, 0, 0)‖ := by simp only [w, w']; ring
    have sDl := sD.add sl
    have e : φ x - ψ x = ∑' p : ι₁ × ι₂, a p.1 * a' p.2 * ((g (x, U p.1, U' p.2) - g (x, 0, U' p.2) -
        g (x, U p.1, 0) + g (x, 0, 0)) - lead g x (U p.1) (U' p.2)) := by
      simp only [φ, ψ]
      rw [tsum_zero_moments hB0 ha ha' h0 h0', lead_tsum ha ha', ← Summable.tsum_sub _ sl]
      · exact tsum_congr fun p => by ring
      · exact sDl.congr fun p => by ring
    rw [e]; exact bD
  -- the integrals of `φ` and `ψ`
  have hψs : ∀ x, ρ < ‖x‖ → ψ x = 0 := fun x hx => lead_supp hsupp hx _ _
  have hψc : Continuous ψ := cont_lead hg _ _
  have e4 : |(∫ x, φ x) - ∫ x, ψ x| ≤ (2 * ρ) ^ 4 * ((∑' s, w s) * (∑' s, w' s) * B₃) := by
    rw [← integral_sub (integrable_of_supp hφc hφs) (integrable_of_supp hψc hψs)]
    exact int_bound hρ (fun x hx => by simp [hφs x hx, hψs x hx]) e3
  have t := abs_sub_le (∑' p : ι₁ × ι₂, a p.1 * a' p.2 * ∑' v : Pt ℤ, g (ptR v + c p.1 p.2, U p.1, U' p.2)) (∫ x, φ x) (∫ x, ψ x)
  have hA : 0 ≤ (∑' s, w s) * (∑' s, w' s) := mul_nonneg (tsum_nonneg hw) (tsum_nonneg hw')
  calc _ ≤ _ := t
    _ ≤ (∑' s, w s) * (∑' s, w' s) * (4 * ((2 * ρ + 3) ^ 4 * B₃)) +
        (2 * ρ) ^ 4 * ((∑' s, w s) * (∑' s, w' s) * B₃) := add_le_add hLat e4
    _ = _ := by simp only [w, w']; ring

end Gen

end YMFlow.M3.Proofs.Annulus
