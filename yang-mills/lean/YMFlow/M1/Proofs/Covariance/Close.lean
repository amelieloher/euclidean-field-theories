module

public import YMFlow.M1.Proofs.Covariance.Lim
public import YMFlow.M1.Statements.Kernels
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.Misc.Misc10
import YMFlow.Lib.Poly.Poly01
public import YMFlow.Lib.Torus.Torus01
import YMFlow.Lib.Torus.Torus02

/-!
# Covariance: the plaquette fields
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Covariance

open YMFlow
open scoped Matrix

/-- The finitely supported field `A ↦ curl A q`. -/
def cq (q : Plaq ℤ) : Link ℤ →₀ ℝ :=
  Finsupp.single (q.1, q.2.1.1) 1 + Finsupp.single (q.1 + unit q.2.1.1, q.2.1.2) 1 -
    Finsupp.single (q.1 + unit q.2.1.2, q.2.1.1) 1 - Finsupp.single (q.1, q.2.1.2) 1

theorem sum_cq (q : Plaq ℤ) (A : Field ℤ ℝ) :
    (cq q).sum (fun e r => r * A e) = curl A q := by
  unfold cq curl
  rw [Finsupp.sum_sub_index (fun _ _ _ => sub_mul _ _ _), Finsupp.sum_sub_index (fun _ _ _ => sub_mul _ _ _),
    Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  simp only [Finsupp.sum_single_index, zero_mul, one_mul]

theorem gcomb_cq {Ω : Type} {N : ℕ} (Y : Ω → Field ℤ (Lie N)) (q : Plaq ℤ) (a : LieIdx N) (ω : Ω) :
    gcomb Y (cq q) a ω = curl (fun e => Lib.Misc.yc Y e a ω) q := by
  rw [← sum_cq]
  rfl

theorem l2inner_finsupp (f : Link ℤ →₀ ℝ) (B : Field ℤ ℝ) :
    l2inner ⇑f B = f.sum (fun e r => r * B e) := by
  unfold l2inner Finsupp.sum
  exact tsum_eq_sum fun e he => by rw [Finsupp.notMem_support_iff.1 he, zero_mul]

theorem isTestField_of_sum (f : Link ℤ →₀ ℝ)
    (h : ∀ φ : Pt ℤ →₀ ℝ, f.sum (fun e r => r * gradFin φ e) = 0) : IsTestField ⇑f :=
  ⟨finsupp_decay f, fun φ => by rw [l2inner_finsupp]; exact h φ⟩

theorem sum_of_testField {f : Link ℤ →₀ ℝ} (hf : IsTestField ⇑f) (φ : Pt ℤ →₀ ℝ) :
    f.sum (fun e r => r * gradFin φ e) = 0 := by
  rw [← l2inner_finsupp]; exact hf.2 φ

theorem isTestField_sub {f g : Link ℤ →₀ ℝ} (hf : IsTestField ⇑f) (hg : IsTestField ⇑g) :
    IsTestField ⇑(f - g) :=
  isTestField_of_sum _ fun φ => by
    rw [Finsupp.sum_sub_index (fun _ _ _ => sub_mul _ _ _), sum_of_testField hf, sum_of_testField hg,
      sub_zero]

theorem isTestField_cq (q : Plaq ℤ) : IsTestField ⇑(cq q) :=
  isTestField_of_sum _ fun φ => by
    rw [sum_cq]
    have : (⇑(gradFin φ) : Field ℤ ℝ) = grad ⇑φ := by
      funext e
      simp [gradFin, Finsupp.onFinset_apply]
    rw [this]
    exact Lib.Poly.curl_grad' _ q

theorem fourierField_single (e : Link ℤ) (c : ℝ) (k : Dir → ℝ) (i : Dir) :
    fourierField ⇑(Finsupp.single e c) k i = if i = e.2 then (c : ℂ) * star (ewave k e.1) else 0 := by
  classical
  unfold fourierField
  rw [tsum_eq_single e.1]
  · by_cases hi : i = e.2
    · subst hi
      simp
    · have : e ≠ (e.1, i) := fun h' => hi (by rw [h'])
      simp [this, hi]
  · intro x hx
    have : e ≠ (x, i) := fun h' => hx (by rw [h'])
    simp [this]

theorem dot_single (k : Dir → ℝ) (e : Link ℤ) (c : ℝ) :
    star (hvec k) ⬝ᵥ fourierField ⇑(Finsupp.single e c) k =
      star (hvec k e.2) * ((c : ℂ) * star (ewave k e.1)) := by
  classical
  simp only [dotProduct, fourierField_single, Pi.star_apply]
  rw [Finset.sum_eq_single e.2]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

theorem ff_add (f g : Link ℤ →₀ ℝ) (k : Dir → ℝ) :
    fourierField ⇑(f + g) k = fourierField ⇑f k + fourierField ⇑g k := by
  rw [Finsupp.coe_add]
  exact fourierField_add (summable_finsupp _) (summable_finsupp _) k

theorem ff_sub (f g : Link ℤ →₀ ℝ) (k : Dir → ℝ) :
    fourierField ⇑(f - g) k = fourierField ⇑f k - fourierField ⇑g k := by
  rw [Finsupp.coe_sub]
  exact (@Lib.Torus.fourierField_sub _ _ (summable_finsupp _) (summable_finsupp _) k)

theorem dot_cq (q : Plaq ℤ) (k : Dir → ℝ) : star (hvec k) ⬝ᵥ fourierField ⇑(cq q) k = 0 := by
  unfold cq
  rw [ff_sub, ff_sub, ff_add]
  simp only [dotProduct_sub, dotProduct_add, dot_single]
  simp only [Lib.Misc.hvec_eq, star_sub, star_one, Lib.Misc.ewave_add', star_mul']
  push_cast
  ring_nf

open MeasureTheory Filter
open scoped Topology

theorem fourier_resid (hL : Facts.Fourier.L1Stmt) (g : Link ℤ →₀ ℝ)
    (hg : ∀ k, star (hvec k) ⬝ᵥ fourierField ⇑g k = 0) (n : ℕ) (k : Dir → ℝ) (hk : hsq k ≠ 0) :
    fourierField ⇑(g - actF ycK (Sn g n)) k =
      ((sfun k ^ n : ℝ) : ℂ) • (piK k *ᵥ fourierField ⇑g k) := by
  rw [ff_sub, fourier_fn hL g n k hk, piK_mulVec, hg k]
  simp only [mul_zero, zero_smul, sub_zero]
  push_cast
  rw [sub_smul, one_smul, sub_sub_cancel]

theorem resid_small {Y : Kern} {R κ : ℝ} (hL : Facts.Fourier.L1Stmt) (hLap : Facts.LaplacianStmt)
    (hκ : 0 ≤ κ) (hG : ∀ k, hsq k ≠ 0 → Good κ k (Y.transInv k)) (hY : Lib.Torus.RowB Y R)
    (g : Link ℤ →₀ ℝ) (hg : ∀ k, star (hvec k) ⬝ᵥ fourierField ⇑g k = 0) :
    Tendsto (fun n => fourierPair Y.transInv ⇑(g - actF ycK (Sn g n)) ⇑(g - actF ycK (Sn g n)))
      atTop (𝓝 0) := by
  have hE := integrable_re hκ hG hLap hY g
  have hlim := tendsto_integral_mul (μ := volume.restrict kbox) hE
    (by filter_upwards [ae_good hκ hG hLap ⇑g] with k hk using hk.2.1)
    (w := fun n k => sfun k ^ n) (fun n => (continuous_sfun.pow n).measurable)
    (fun n => Eventually.of_forall fun k => by
      rw [abs_of_nonneg (pow_nonneg (sfun_nonneg k) _)]
      exact pow_le_one₀ (sfun_nonneg k) (sfun_le_one k))
    (by
      filter_upwards [ae_good hκ hG hLap ⇑g, Lib.Misc.ae_ne_zero_kbox, ae_restrict_mem (measurableSet_Icc
        (a := fun _ : Dir => -Real.pi) (b := fun _ : Dir => Real.pi))] with k hk hk0 hkb
      have hp := (hLap.2.2.2 k hkb hk0).1
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (sfun_nonneg k) (sfun_lt_one hp.ne'))
  have hlim' := hlim.const_mul (((2 * Real.pi) ^ 4)⁻¹)
  rw [mul_zero] at hlim'
  refine hlim'.congr fun n => ?_
  rw [fourierPair_eq hκ hG hLap]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [Fq_mul hκ hG hLap ⇑(g - actF ycK (Sn g n)) ⇑g (fun k => sfun k ^ n)
    (fun k hk => fourier_resid hL g hg n k hk)] with k hk
  rw [hk]

end YMFlow.M1.Covariance
