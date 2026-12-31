module

public import Phi44Eps.Statements.S20.GainStatements
public import Phi44Eps.Proofs.S20.Mixed.Tree
import Phi44Eps.Proofs.S15.GoodBounds.Sums
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S20.Kernels.Weight
import Phi44Eps.Proofs.S5.Limits.Torus
import Phi44Eps.Proofs.S5.FreeInequalities.Invariant
import Phi44Eps.Proofs.S5.FreeLaws.Embed

/-!
# Sums of the quartic cumulant of the torus

Paper `paper/phi44eps.tex`, lines 9088–9100. The quartic cumulant of the torus is invariant under translations, so the sum over four sites is a sum over the families with the first site at the origin
(`sum_quartic`). Such a sum is a sum over families in `ℤ³`, and there (e.vol.zero4) replaces the cumulant of the torus by that of the critical field (`torus_sub_critical_le`). The function `tri K C` is bounded and
Lipschitz continuous, if `C` is (`abs_tri_le`, `tri_lipschitz`).
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.LongWave

variable {N : ℕ} [NeZero N] {ε : ℝ} {g : ℝ≥0∞} {lam r : ℝ}

private theorem law_translate (a : TorusSite N) : (torusCutLaw N ε g lam r 0).map (fun φ x => φ (x + a)) = torusCutLaw N ε g lam r 0 := by
  refine (FreeInequalities.ferroLaw_map_equiv (Equiv.addRight a) g (-lam) (torusMatrix N ε lam (torusCutKernel N ε r)) 0).trans ?_
  have e : (torusMatrix N ε lam (torusCutKernel N ε r)).submatrix (Equiv.addRight a) (Equiv.addRight a) = torusMatrix N ε lam (torusCutKernel N ε r) := by
    ext x y
    simp only [Matrix.submatrix_apply, Equiv.coe_addRight, torusMatrix, add_sub_add_right_eq_sub, add_left_inj]
  rw [e]
  rfl

private theorem cumulant_translate (a : TorusSite N) (x : Fin 4 → TorusSite N) :
    signedCumulant (torusCutLaw N ε g lam r 0) (fun i => x i + a) = signedCumulant (torusCutLaw N ε g lam r 0) x := by
  have h := law_translate (N := N) (ε := ε) (g := g) (lam := lam) (r := r) a
  conv_rhs => rw [← h]
  exact (FreeLaws.signedCumulant_map _ (fun z : TorusSite N => z + a) x).symm

/-- The families `(0, x₂, x₃, x₄)`. -/
@[expose] def pinEquiv (X : Type) [Zero X] : (X × X × X) ≃ PinnedFamily X 4 where
  toFun x := ⟨![0, x.1, x.2.1, x.2.2], fun i hi => by obtain rfl : i = 0 := Fin.ext hi; rfl⟩
  invFun y := (y.1 1, y.1 2, y.1 3)
  left_inv _ := rfl
  right_inv y := by
    apply Subtype.ext
    funext i
    fin_cases i
    · exact (y.2 0 rfl).symm
    all_goals rfl

/-- The sum over four sites as a sum over pinned families. -/
theorem sum_quartic (f : TorusSite N → TorusSite N → TorusSite N → ℝ) :
    ∑ y, ∑ y', ∑ z, ∑ z', signedCumulant (torusCutLaw N ε g lam r 0) ![y, y', z, z'] * f y z z' =
      ∑ p : PinnedFamily (TorusSite N) 4, signedCumulant (torusCutLaw N ε g lam r 0) p.1 * ∑ y, f y (p.1 2 + y) (p.1 3 + y) := by
  have h1 (y : TorusSite N) : ∑ y', ∑ z, ∑ z', signedCumulant (torusCutLaw N ε g lam r 0) ![y, y', z, z'] * f y z z' =
      ∑ y', ∑ z, ∑ z', signedCumulant (torusCutLaw N ε g lam r 0) ![0, y', z, z'] * f y (z + y) (z' + y) := by
    rw [← Equiv.sum_comp (Equiv.addRight y)]
    refine sum_congr rfl fun y' _ => ?_
    rw [← Equiv.sum_comp (Equiv.addRight y)]
    refine sum_congr rfl fun z _ => ?_
    rw [← Equiv.sum_comp (Equiv.addRight y)]
    refine sum_congr rfl fun z' _ => ?_
    simp only [Equiv.coe_addRight]
    rw [← cumulant_translate y ![0, y', z, z']]
    congr 2
    funext i
    fin_cases i <;> simp
  rw [sum_congr rfl fun y _ => h1 y, ← (pinEquiv (TorusSite N)).sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [mul_sum]
  rfl

/-- The quartic cumulant tested with the kernels `K`, `C`, `C` seen from the site `x`. -/
theorem sum_quartic_tri (K C : TorusField N) (x : TorusSite N) :
    ∑ y, ∑ y', ∑ z, ∑ z', signedCumulant (torusCutLaw N ε g lam r 0) ![y, y', z, z'] * K (x - y) * C (x - z) * C (x - z') =
      ∑ p : PinnedFamily (TorusSite N) 4, signedCumulant (torusCutLaw N ε g lam r 0) p.1 * tri K C p.1 := by
  have h := sum_quartic (N := N) (ε := ε) (g := g) (lam := lam) (r := r) fun y z z' => K (x - y) * (C (x - z) * C (x - z'))
  simp only [← mul_assoc] at h ⊢
  rw [h]
  refine sum_congr rfl fun p _ => ?_
  congr 1
  rw [tri, ← Equiv.sum_comp (Equiv.subLeft x)]
  refine sum_congr rfl fun y _ => ?_
  have h0 : p.1 0 = 0 := p.2 0 rfl
  simp only [Equiv.subLeft_apply, h0, sub_zero, mul_assoc]
  rw [show x - (x - y) = y by abel, show x - (p.1 2 + (x - y)) = y - p.1 2 by abel, show x - (p.1 3 + (x - y)) = y - p.1 3 by abel]

/-- (e.vol.zero4), tested with a bounded function. -/
theorem torus_sub_critical_le {K : GoodTorusConstants} {Rstar R : ℝ} (hG : IsGoodUpTo K Rstar ε g lam N R) (hr : r ∈ Set.Icc Rstar R) (hr0 : 0 < r) {Φ : (Fin 4 → TorusSite N) → ℝ} {A : ℝ} (hΦ : ∀ v, |Φ v| ≤ A)
    (hs : Summable fun x : PinnedFamily Site 4 => signedCumulant (criticalCutLaw ε g r 0) x.1 * Φ fun i => torusProj N (x.1 i)) :
    |∑ p : PinnedFamily (TorusSite N) 4, signedCumulant (torusCutLaw N ε g lam r 0) p.1 * Φ p.1 -
      ∑' x : PinnedFamily Site 4, signedCumulant (criticalCutLaw ε g r 0) x.1 * Φ (fun i => torusProj N (x.1 i))| ≤
      A * (runningCoupling ε g (criticalMass ε g) r ^ 2 * r ^ (3 + 2 * alphaExp ε)) := by
  have hA : 0 ≤ A := (abs_nonneg _).trans (hΦ 0)
  obtain ⟨i1, b1⟩ := hG.fourthCumulant r hr
  set F : PinnedFamily Site 4 → ℝ := fun x => signedCumulant (torusFieldLaw N ε g lam (ENNReal.ofReal r) 0) x.1 with hF
  have h1 : HasSum (fun x : PinnedFamily Site 4 => F x * Φ fun i => torusProj N (x.1 i)) (∑ p : PinnedFamily (TorusSite N) 4, signedCumulant (torusCutLaw N ε g lam r 0) p.1 * Φ p.1) := by
    have h2 := hasSum_fintype fun p : PinnedFamily (TorusSite N) 4 => signedCumulant (torusCutLaw N ε g lam r 0) p.1 * Φ p.1
    refine (GoodBounds.repFamily_injective.hasSum_iff fun x hx => ?_).1 (h2.congr_fun fun p => ?_)
    · by_contra h0
      refine hx ⟨⟨fun i => torusProj N (x.1 i), fun i hi => ?_⟩, Subtype.ext (funext fun i => ?_)⟩
      · change torusProj N (x.1 i) = 0
        rw [x.2 i hi]
        funext k
        simp [torusProj]
      · by_contra h1
        exact h0 (by rw [hF]; simp only; rw [Limits.signedCumulant_torusFieldLaw_of_notMem (j := i) h1, zero_mul])
    · simp only [Function.comp, hF]
      rw [GoodBounds.signedCumulant_rep, ObsLaws.cutLawTop_ofReal hr0]
      simp only [GoodBounds.repFamily, torusProj_torusRep]
  have hle (x : PinnedFamily Site 4) : ‖F x * (Φ fun i => torusProj N (x.1 i)) - signedCumulant (criticalCutLaw ε g r 0) x.1 * Φ fun i => torusProj N (x.1 i)‖ ≤
      A * (Real.exp (K.c * siteDiam x.1 / r) * |F x - signedCumulant (criticalCutLaw ε g r 0) x.1|) := by
    have h3 : 1 ≤ Real.exp (K.c * siteDiam x.1 / r) := Real.one_le_exp (div_nonneg (mul_nonneg K.c_pos.le Metric.diam_nonneg) hr0.le)
    rw [← sub_mul, Real.norm_eq_abs, abs_mul, mul_comm]
    exact mul_le_mul (hΦ _) (le_mul_of_one_le_left (abs_nonneg _) h3) (abs_nonneg _) hA
  rw [← (h1.sub hs.hasSum).tsum_eq, ← Real.norm_eq_abs]
  refine (tsum_of_norm_bounded (i1.hasSum.mul_left A) hle).trans (mul_le_mul_of_nonneg_left b1 hA)

/-! ### The function of the three kernels -/

omit [NeZero N] in
private theorem sum_abs_shift [Fintype (TorusSite N)] (K : TorusField N) (a : TorusSite N) : ∑ w, |K (w - a)| = ∑ w, |K w| := (Equiv.subRight a).sum_comp fun w => |K w|

theorem abs_tri_le {K C : TorusField N} {c : ℝ} (hc : ∀ x, |C x| ≤ c) (v : Fin 4 → TorusSite N) : |tri K C v| ≤ (∑ w, |K w|) * c ^ 2 := by
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0)
  rw [tri, ← sum_abs_shift K (v 0), sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun w _ => ?_)
  rw [abs_mul, abs_mul, sq]
  gcongr <;> exact hc _

omit [NeZero N] in
private theorem torusProj_sub (x y : Site) : torusProj N (x - y) = torusProj N x - torusProj N y := by
  funext i
  simp [torusProj]

private theorem norm_scaled (hr : 0 < r) (a b : Site) : torusNorm (torusProj N a - torusProj N b) / r ≤ ‖scaledSite r a - scaledSite r b‖ := by
  have h : scaledSite r a - scaledSite r b = r⁻¹ • siteToSpace (a - b) := by
    ext i
    simp [scaledSite, siteToSpace, mul_sub]
  rw [← torusProj_sub, h, norm_smul, Real.norm_of_nonneg (inv_pos.2 hr).le, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (LowerKernel.torusNorm_torusProj_le _) (inv_pos.2 hr).le

/-- `tri K C` is Lipschitz continuous at the scale `r` in the last two sites. -/
theorem tri_lipschitz (hr : 0 < r) {K C : TorusField N} {c L : ℝ} (hc : ∀ x, |C x| ≤ c) (hL : 0 ≤ L) (hC : ∀ x y, |C x - C y| ≤ L * (torusNorm (x - y) / r)) (a b a' b' : Site) :
    |tri K C (fun i => torusProj N ((![0, 0, a, b] : Fin 4 → Site) i)) - tri K C (fun i => torusProj N ((![0, 0, a', b'] : Fin 4 → Site) i))| ≤
      (∑ w, |K w|) * (c * L) * (‖scaledSite r a - scaledSite r a'‖ + ‖scaledSite r b - scaledSite r b'‖) := by
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0)
  have h0 : torusProj N 0 = 0 := by funext i; simp [torusProj]
  have h1 (p q w : TorusSite N) (u u' : Site) (hp : p = torusProj N u) (hq : q = torusProj N u') : |C (w - p) - C (w - q)| ≤ L * ‖scaledSite r u - scaledSite r u'‖ := by
    refine (hC _ _).trans (mul_le_mul_of_nonneg_left ?_ hL)
    rw [hp, hq, show w - torusProj N u - (w - torusProj N u') = torusProj N u' - torusProj N u by abel, norm_sub_rev]
    exact norm_scaled hr _ _
  simp only [tri, Matrix.cons_val, h0, sub_zero]
  rw [← sum_sub_distrib, sum_mul, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun w _ => ?_)
  have h2 := h1 _ _ w a a' rfl rfl
  have h3 := h1 _ _ w b b' rfl rfl
  rw [← mul_sub, abs_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc |C (w - torusProj N a) * C (w - torusProj N b) - C (w - torusProj N a') * C (w - torusProj N b')|
      = |(C (w - torusProj N a) - C (w - torusProj N a')) * C (w - torusProj N b) + C (w - torusProj N a') * (C (w - torusProj N b) - C (w - torusProj N b'))| := by ring_nf
    _ ≤ |C (w - torusProj N a) - C (w - torusProj N a')| * |C (w - torusProj N b)| + |C (w - torusProj N a')| * |C (w - torusProj N b) - C (w - torusProj N b')| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
    _ ≤ L * ‖scaledSite r a - scaledSite r a'‖ * c + c * (L * ‖scaledSite r b - scaledSite r b'‖) := by
        gcongr
        · exact hc _
        · exact hc _
    _ = _ := by ring

end Phi44Eps.Proofs.LongWave
