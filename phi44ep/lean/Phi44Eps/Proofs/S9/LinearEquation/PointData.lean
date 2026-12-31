module

public import Phi44Eps.Proofs.S9.LinearEquation.SoftProbe
public import Phi44Eps.Proofs.S9.LinearEquation.Split
public import Phi44Eps.Proofs.S9.Transfer.Identities
public import Phi44Eps.Proofs.S9.Transfer.Rapid
import Phi44Eps.Proofs.S9.LinearEquation.Fast
import Phi44Eps.Proofs.S9.Derivatives.Probe
import Phi44Eps.Proofs.S10.Calculus.Tests

/-!
# The error of the trace and of the drift, at a fixed source

Paper `paper/phi44eps.tex`, line 3282. `PointData` collects what is used of the derivatives of `log Z` at one source: they are linear, and on unit probes at the points `M x_j` they are at most `K (1+a(x_j)) e^{-c diam x}` with an amplitude `a`
(Proposition 9.3). For the first factor of e.src.sources this gives the bound of `tr((Q^{(i)}-Q) ∂²W)` on unit probes (`exists_trace_error`).
-/

public section

open Finset

namespace Phi44Eps.Proofs.LinearEq

open KernelNorm Transfer

/-- The derivatives of a function of the source at one source `h`, in units of `M`. -/
structure PointData (ε M K c : ℝ) (T : SourceJet) (h : Field) (amp : Space → ℝ) : Prop where
  one_le : 1 ≤ M
  nonneg : 0 ≤ K
  pos : 0 < c
  le : c ≤ 1 / 4
  amp_nonneg : ∀ x, 0 ≤ amp x
  amp_shift : ∀ x y, 1 + amp x ≤ (1 + ‖x - y‖) * (1 + amp y)
  source : IsSource h
  linear : ∀ n, 1 ≤ n → IsLinearAt T n h
  bound : ∀ m, 1 ≤ m → ∀ N, ∃ C, JetBound T m N 1 C
  value : ∀ n, n ≤ 10 → ∀ (x : Fin n → Space) (q : Fin n → Field), (∀ j, IsUnitProbe ε M (M • x j) (q j)) → ∀ j, |T n h q| ≤ K * (1 + amp (x j)) * Real.exp (-(c * configDiam x))

variable {ε M K c : ℝ} {T : SourceJet} {h : Field} {amp : Space → ℝ} {l : ℕ}

/-! ### Diameters -/

private theorem diam_update_le {n : ℕ} {a b : Fin n → Space} (j : Fin n) (h : ∀ i, i ≠ j → a i = b i) : configDiam a ≤ configDiam b + ‖a j - b j‖ := by
  refine configDiam_le (add_nonneg (configDiam_nonneg b) (norm_nonneg _)) fun i k => ?_
  have h0 := configDiam_nonneg b
  have h1 := norm_nonneg (a j - b j)
  by_cases hi : i = j <;> by_cases hk : k = j
  · subst hi; subst hk
    rw [sub_self, norm_zero]
    linarith
  · subst hi
    rw [h k hk]
    have := norm_sub_le_norm_sub_add_norm_sub (a i) (b i) (b k)
    linarith [dist_le_configDiam b i k]
  · subst hk
    rw [h i hi]
    have := norm_sub_le_norm_sub_add_norm_sub (b i) (b k) (a k)
    rw [norm_sub_rev (b k)] at this
    linarith [dist_le_configDiam b i k]
  · rw [h i hi, h k hk]
    linarith [dist_le_configDiam b i k]

theorem exp_diam_slow (hc : 0 ≤ c) {n : ℕ} {a b : Fin n → Space} (j : Fin n) (h : ∀ i, i ≠ j → a i = b i) :
    Real.exp (-(c * configDiam a)) ≤ Real.exp (c * ‖a j - b j‖) * Real.exp (-(c * configDiam b)) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 := diam_update_le j fun i hi => (h i hi).symm
  rw [norm_sub_rev] at h1
  nlinarith

theorem join_ne_last {n : ℕ} (x : Fin n → Space) (u v : Space) (i : Fin (n + 1)) (hi : i ≠ Fin.last n) : join x u i = join x v i := by
  obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.2 hi
  rw [join_castSucc, join_castSucc]

theorem diam_le_join {n : ℕ} (x : Fin n → Space) (u : Space) : configDiam x ≤ configDiam (join x u) :=
  configDiam_le (configDiam_nonneg _) fun i j => by simpa only [join_castSucc] using dist_le_configDiam (join x u) i.castSucc j.castSucc

theorem dist_le_join {n : ℕ} (x : Fin n → Space) (u : Space) (i : Fin n) : ‖u - x i‖ ≤ configDiam (join x u) := by
  simpa only [join_castSucc, join_last] using dist_le_configDiam (join x u) (Fin.last n) i.castSucc

/-! ### Probes -/

theorem probe_snoc {n : ℕ} {x : Fin n → Space} {q : Fin n → Field} (hq : ∀ j, IsUnitProbe ε M (M • x j) (q j)) {u : Space} {p : Field} (hp : IsUnitProbe ε M (M • u) p) :
    ∀ j, IsUnitProbe ε M (M • join x u j) (snoc q p j) := by
  intro j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · rwa [join_last, snoc_last]
  · rw [join_castSucc, snoc_castSucc]
    exact hq j

theorem snoc_linear (H : PointData ε M K c T h amp) {n : ℕ} {q : Fin n → Field} (hq : ∀ i, (q i).support.Finite) : IsFiniteLinear fun u => T (n + 1) h (snoc q u) := by
  intro u v a b hu hv
  dsimp only
  rw [snoc_eq_update q (a • u + b • v), snoc_eq_update q u, snoc_eq_update q v]
  exact H.linear (n + 1) (Nat.le_add_left 1 n) _ (finite_snoc hq (by simp)) _ u v a b hu hv

private theorem snoc_linear' (H : PointData ε M K c T h amp) {n : ℕ} {q : Fin n → Field} (hq : ∀ i, (q i).support.Finite) {p : Field} (hp : p.support.Finite) : IsFiniteLinear fun u => T (n + 1 + 1) h (snoc (snoc q u) p) := by
  intro u v a b hu hv
  have h1 (w : Field) : snoc (snoc q w) p = Function.update (snoc (snoc q 0) p) (Fin.last n).castSucc w := by
    rw [snoc_eq_update q w]
    simp only [snoc, Fin.snoc_update]
  dsimp only
  rw [h1 (a • u + b • v), h1 u, h1 v]
  exact H.linear (n + 1 + 1) (by omega) _ (finite_snoc (finite_snoc hq (by simp)) hp) _ u v a b hu hv

theorem siteDecay_eq (hM : 0 < M) (z y : Site) : siteDecay M (z - y) = Real.exp (-‖scaledSite M z - scaledSite M y‖) := by
  have h1 : scaledSite M z - scaledSite M y = M⁻¹ • siteToSpace (z - y) := by
    ext i
    simp [scaledSite, siteToSpace]
    ring
  rw [h1, norm_smul, norm_inv, Real.norm_of_nonneg hM.le, siteDecay, siteNorm]
  congr 2
  rw [div_eq_inv_mul]

theorem heatError_fast (hM : 1 ≤ M) : Fast (heatError M) := by
  obtain ⟨L, -, hL⟩ := exists_kernel_size
  refine fast_of_exp (C := L * M⁻¹ ^ 5) (c := 1) (M := M) one_pos (by linarith) fun x => (hL M hM x).2.2.trans_eq ?_
  have h1 := siteDecay_eq (M := M) (by linarith) x 0
  have h2 : scaledSite M 0 = 0 := by
    ext i
    simp [scaledSite, siteToSpace]
  rw [sub_zero, h2, sub_zero] at h1
  rw [h1, one_mul]

/-! ### The trace -/

theorem PointData.summable_trace (H : PointData ε M K c T h amp) (hl : 1 ≤ l) {q : Fin l → Field} (hq : ∀ i, (q i).support.Finite) :
    Summable fun p : Site × Site => heatError M (p.1 - p.2) * T (l + 1 + 1) h (snoc (snoc q (Pi.single p.1 1)) (Pi.single p.2 1)) := by
  obtain ⟨A, hA, hh⟩ := exists_growsBy H.source
  obtain ⟨C, hC⟩ := H.bound (l + 1 + 1) (by omega) (0 + 8)
  obtain ⟨κ, -, hκ⟩ := heatError_fast H.one_le 0
  refine (linear_tsum (F := fun (y : Site × Site) (q : Fin l → Field) => heatError M (y.1 - y.2) * T (l + 1 + 1) h (snoc (snoc q (Pi.single y.1 1)) (Pi.single y.2 1))) (fun y q hq i u v a b hu hv => ?_)
    fun x => Transfer.summable_trace hC hA hh (K := fun p => heatError M (p.1 - p.2)) (κ := κ) (fun p => (hκ _).trans_eq (by simp)) hl x).1 q hq
  have hup (w : Field) : snoc (snoc (Function.update q i w) (Pi.single y.1 1)) (Pi.single y.2 1) = Function.update (snoc (snoc q (Pi.single y.1 1)) (Pi.single y.2 1)) i.castSucc.castSucc w := by
    simp only [snoc, Fin.snoc_update]
  simp only [hup]
  rw [H.linear _ (by omega) _ (finite_snoc (finite_snoc hq (finite_support_single _)) (finite_support_single _)) _ u v a b hu hv]
  ring

/-- **The error of the trace.** -/
theorem exists_trace_error {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε M K : ℝ} {T : SourceJet} {h : Field} {amp : Space → ℝ}, PointData ε M K c T h amp → ∀ {l : ℕ} (hl : 1 ≤ l), l ≤ 8 → ∀ (x : Fin l → Space) (q : Fin l → Field), (∀ j, IsUnitProbe ε M (M • x j) (q j)) →
    (∀ j, (q j).support.Finite) → |jetTrace (heatError M) T l h q| ≤ C * K * M⁻¹ ^ 5 * M ^ (3 + alphaExp ε) * (1 + amp (x ⟨0, hl⟩)) * Real.exp (-(c / 2 * configDiam x)) := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_soft_probe zero_le_one
  obtain ⟨C₂, hC₂, h2⟩ := exists_pairing_le
  obtain ⟨C₃, hC₃, h3⟩ := exists_site_sum (half_pos hc)
  refine ⟨C₂ * (C₁ ^ 2 * C₃), by positivity, fun {ε M K T h amp} H {l} hl hl8 x q hq hfin => ?_⟩
  have hM0 : 0 < M := by linarith [H.one_le]
  have hK := H.nonneg
  set a := 1 + amp (x ⟨0, hl⟩) with ha
  have ha0 : 0 ≤ a := by linarith [H.amp_nonneg (x ⟨0, hl⟩)]
  let Ψ : Field → Field → ℝ := fun u v => T (l + 1 + 1) h (snoc (snoc q u) v)
  have hΨ : IsFiniteBilinear Ψ := ⟨fun v hv => snoc_linear' H hfin hv, fun u hu => snoc_linear H (finite_snoc hfin hu)⟩
  let D (u v : Space) : ℝ := configDiam (join (join x u) v)
  have hval (u v : Space) (p p' : Field) (hp : IsUnitProbe ε M (M • u) p) (hp' : IsUnitProbe ε M (M • v) p') : |Ψ p p'| ≤ K * a * Real.exp (-(c * D u v)) := by
    have := H.value (l + 1 + 1) (by omega) (join (join x u) v) _ (probe_snoc (probe_snoc hq hp) hp') (Fin.castSucc (Fin.castSucc ⟨0, hl⟩))
    rwa [join_castSucc, join_castSucc] at this
  have hexp (t : ℝ) (ht : 0 ≤ t) : Real.exp (c * t) ≤ Real.exp (t / 2) := Real.exp_le_exp.2 (by nlinarith [H.le])
  have hKa : 0 ≤ K * a := mul_nonneg hK ha0
  have hslow1 (v u u' : Space) : K * a * Real.exp (-(c * D u v)) ≤ 1 * Real.exp (‖u - u'‖ / 2) * (K * a * Real.exp (-(c * D u' v))) := by
    have h4 := exp_diam_slow hc.le (a := join (join x u) v) (b := join (join x u') v) (Fin.last l).castSucc fun i hi => by
      refine Fin.lastCases ?_ (fun i hi => ?_) i hi
      · intro _
        rw [join_last, join_last]
      · rw [join_castSucc, join_castSucc]
        exact join_ne_last x u u' i fun h => hi (by rw [h])
    rw [join_castSucc, join_castSucc, join_last, join_last] at h4
    calc _ ≤ K * a * (Real.exp (‖u - u'‖ / 2) * Real.exp (-(c * D u' v))) := mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_right (hexp _ (norm_nonneg _)) (Real.exp_pos _).le)) hKa
      _ = _ := by ring
  have hslow2 (u v v' : Space) : C₁ * (K * a * Real.exp (-(c * D u v))) ≤ 1 * Real.exp (‖v - v'‖ / 2) * (C₁ * (K * a * Real.exp (-(c * D u v')))) := by
    have h4 := exp_diam_slow hc.le (a := join (join x u) v) (b := join (join x u) v') (Fin.last (l + 1)) fun i hi => join_ne_last _ v v' i hi
    rw [join_last, join_last] at h4
    calc _ ≤ C₁ * (K * a * (Real.exp (‖v - v'‖ / 2) * Real.exp (-(c * D u v')))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_right (hexp _ (norm_nonneg _)) (Real.exp_pos _).le)) hKa) hC₁
      _ = _ := by ring
  have hP (y : Site) (A B : Field) (hA : A.support.Finite) (hB : B.support.Finite) (hA' : ∀ z, |A z| ≤ M ^ (-((3 + alphaExp ε) / 2)) * siteDecay M (z - y)) (hB' : ∀ z, |B z| ≤ M ^ (-((3 + alphaExp ε) / 2)) * siteDecay M (z - y)) :
      |Ψ A B| ≤ C₁ ^ 2 * (K * a * Real.exp (-(c / 2 * configDiam x))) * Real.exp (-(c / 2 * ‖scaledSite M y - x ⟨0, hl⟩‖)) := by
    simp only [siteDecay_eq hM0] at hA' hB'
    have k1 (v : Space) (p : Field) (hp : IsUnitProbe ε M (M • v) p) : |Ψ A p| ≤ C₁ * (K * a * Real.exp (-(c * D (scaledSite M y) v))) :=
      h1 H.one_le (hΨ.left p (Derivatives.probe_finite hp)) (fun u p' hp' => hval u v p' p hp' hp) (hslow1 v) (scaledSite M y) hA hA'
    have k2 := h1 H.one_le (hΨ.right A hA) k1 (hslow2 (scaledSite M y)) (scaledSite M y) hB hB'
    have k3 : configDiam x ≤ D (scaledSite M y) (scaledSite M y) := (diam_le_join x _).trans (diam_le_join _ _)
    have k4 : ‖scaledSite M y - x ⟨0, hl⟩‖ ≤ D (scaledSite M y) (scaledSite M y) := (dist_le_join x _ _).trans (diam_le_join _ _)
    refine k2.trans ?_
    calc _ ≤ C₁ * (C₁ * (K * a * (Real.exp (-(c / 2 * configDiam x)) * Real.exp (-(c / 2 * ‖scaledSite M y - x ⟨0, hl⟩‖))))) := by
          rw [← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hKa) hC₁) hC₁
          nlinarith
      _ = _ := by ring
  have hE := Real.exp_pos (-(c / 2 * configDiam x))
  have h5 := h2 H.one_le hΨ hP (Q := C₁ ^ 2 * (K * a * Real.exp (-(c / 2 * configDiam x))) * (C₃ * M ^ 3)) (fun F => by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (h3 M H.one_le _ F) (by positivity)) (H.summable_trace hl hfin)
  refine (show |jetTrace (heatError M) T l h q| ≤ _ from h5).trans_eq ?_
  have h6 : M⁻¹ ^ 8 * M ^ 3 = M⁻¹ ^ 5 := by field_simp
  calc _ = C₂ * (C₁ ^ 2 * C₃) * K * (M⁻¹ ^ 8 * M ^ 3) * M ^ (3 + alphaExp ε) * a * Real.exp (-(c / 2 * configDiam x)) := by ring
    _ = _ := by rw [h6]

end Phi44Eps.Proofs.LinearEq
