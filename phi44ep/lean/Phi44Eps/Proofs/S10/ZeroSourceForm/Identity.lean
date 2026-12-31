module

public import Phi44Eps.Statements.S10.FixedPoint
public import Phi44Eps.Statements.S7.FlowStatements
import Phi44Eps.Proofs.S7.Series.Kernel
import Phi44Eps.Proofs.S7.Series.Shape
import Phi44Eps.Proofs.S7.Scaled.Reindex
import Phi44Eps.Proofs.Foundations.CumulantAlgebra.Multilinear
import Phi44Eps.Proofs.S5.FreeInequalities.Inequalities
import Phi44Eps.Proofs.S5.FreeInequalities.Passage
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! The exact lattice identity at zero source, paper lines 3418–3423. -/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.ZeroSourceForm

private theorem finite_lattice_support {R : ℝ} (hR : 0 < R) {q : Space → ℝ}
    (hq : HasCompactSupport q) : (fun x : Site => q (scaledSite R x)).support.Finite := by
  obtain ⟨B, hB⟩ := hq.isCompact.isBounded.exists_norm_le
  let L : ℤ := ⌈R * B⌉
  refine (Set.Finite.pi' (fun _ : Fin 3 => Set.finite_Icc (-L) L)).subset ?_
  intro x hx
  have hb : ‖scaledSite R x‖ ≤ B := hB _ (subset_tsupport _ hx)
  intro k
  constructor
  all_goals
    have hc := (PiLp.norm_apply_le (scaledSite R x) k).trans hb
    change ‖R⁻¹ * (x k : ℝ)‖ ≤ B at hc
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hR)] at hc
    have h : |(x k : ℝ)| ≤ R * B := by
      rwa [inv_mul_le_iff₀ hR] at hc
    have h' := h.trans (Int.le_ceil (R * B))
    have h'' := abs_le.mp h'
    first | exact_mod_cast h''.1 | exact_mod_cast h''.2

private theorem scaledSite_add (R : ℝ) (x y : Site) :
    scaledSite R (x + y) = scaledSite R x + scaledSite R y := by
  ext k
  simp [scaledSite, siteToSpace, mul_add]

private def pinEquiv {m : ℕ} (hm : 0 < m) :
    PinnedFamily Site m × Site ≃ (Fin m → Site) where
  toFun p i := p.1.1 i + p.2
  invFun u := (⟨fun i => u i - u ⟨0, hm⟩, fun i hi => by
    obtain rfl : i = ⟨0, hm⟩ := Fin.ext hi
    exact sub_self _⟩, u ⟨0, hm⟩)
  left_inv p := by
    have h0 := p.1.2 ⟨0, hm⟩ rfl
    refine Prod.ext (Subtype.ext (funext fun i => ?_)) ?_
    · simp [h0]
    · simp [h0]
  right_inv u := by funext i; simp

private theorem pairing_expansion {μ : Measure Field} (hμ : HasExpMoments μ)
    {m : ℕ} (k : Fin m → Field) (hk : ∀ i, (k i).support.Finite) :
    logZDeriv μ k = ∑' x : Fin m → Site, (∏ i, k i (x i)) *
      jointCumulant μ (fun i φ => φ (x i)) := by
  classical
  let s := univ.biUnion fun i => (hk i).toFinset
  have hks (i : Fin m) (x : Site) (hx : x ∉ s) : k i x = 0 := by
    by_contra hn
    exact hx (mem_biUnion.mpr ⟨i, mem_univ _, (Set.Finite.mem_toFinset _).mpr hn⟩)
  have := hμ.1
  have hsum : logZDeriv μ k = ∑ c : Fin m → s, (∏ i, k i (c i)) *
      jointCumulant μ (fun i φ => φ (c i)) := by
    rw [← (jointCumulantMultilinear Field μ (Fin m) s (fun i x => k i x)
      (fun _ x φ => φ x) fun c Q => FreeInequalities.integrable_prod hμ Q fun i => (c i : Site)).2]
    unfold logZDeriv
    congr 1
    funext i φ
    rw [sum_coe_sort s (fun x => k i x * φ x)]
    unfold fieldPairing
    exact tsum_eq_sum fun x hx => by rw [hks i x hx, zero_mul]
  have hinj : Function.Injective fun (c : Fin m → s) i => (c i : Site) :=
    fun c c' h => funext fun i => Subtype.ext (congrFun h i)
  rw [hsum, ← hinj.tsum_eq (f := fun x : Fin m → Site =>
    (∏ i, k i (x i)) * jointCumulant μ (fun i φ => φ (x i))) fun x hx => ?_,
    tsum_fintype]
  have h : ∀ i, x i ∈ s := fun i => by
    by_contra hi
    exact hx (mul_eq_zero_of_left (prod_eq_zero (mem_univ i) (hks i _ hi)) _)
  exact ⟨fun i => ⟨x i, h i⟩, rfl⟩

private theorem finite_product_support {m : ℕ} {R : ℝ} (hR : 0 < R)
    {q : Fin m → Space → ℝ} (hq : ∀ i, HasCompactSupport (q i)) :
    (fun x : Fin m → Site => ∏ i, q i (scaledSite R (x i))).support.Finite := by
  classical
  let s := fun i => (finite_lattice_support hR (hq i)).toFinset
  have hfin : (Set.range fun c : (∀ i, s i) => fun i => (c i : Site)).Finite :=
    Set.finite_range _
  refine hfin.subset fun x hx => ?_
  have h : ∀ i, x i ∈ s i := fun i => by
    by_contra hi
    have hz : q i (scaledSite R (x i)) = 0 := by
      simpa [s, Function.mem_support] using hi
    exact hx (prod_eq_zero (mem_univ i) hz)
  exact ⟨fun i => ⟨x i, h i⟩, rfl⟩

private theorem shape_scalar {n : ℕ} {ε R χ : ℝ} (hR : 0 < R) (hχ : 0 < χ) :
    (R ^ (-alphaExp ε) * χ) ^ (2 * n) *
        (R ^ (n * alphaExp ε - 3 * (n - 1)) / χ ^ (2 * n)) * R ^ (-3 : ℝ) =
      (R ^ (-((3 + alphaExp ε) / 2))) ^ (2 * n) := by
  rw [mul_pow, ← Real.rpow_mul_natCast hR.le, ← Real.rpow_mul_natCast hR.le]
  field_simp
  rw [← Real.rpow_add hR, ← Real.rpow_add hR]
  congr 1
  push_cast
  ring

/-- The first equality of (e.fix.zero), with the lattice translation sum. -/
theorem lattice_identity {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} {g : ℝ≥0∞}
    {lam R : ℝ} (hp : IsFlowParam ε g lam) (hR : 0 < R)
    (hχ : cutSusceptibility ε g lam R < ⊤)
    (q : Fin (2 * n) → Space → ℝ) (hq : ∀ i, HasCompactSupport (q i)) :
    runningWDeriv ε g lam R 0 q = (-1) ^ (n - 1) * scaledChi ε g lam R ^ (2 * n) *
        ∫ z, R ^ (-3 : ℝ) * ∑' x : Site, ∏ i, q i (scaledSite R x + z i) ∂runningShape ε g lam R n := by
  classical
  have hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨hp.1, by linarith [hp.2.1]⟩
  have hJ := FlowSeries.isInteractionKernel_cutKernel hε lam hR
  have hμ : HasExpMoments (cutLaw ε g lam R 0) :=
    (freeStateCumulantSigns g (-lam) _ hp.2.2 hJ).2.1
  have hseries := shapeSeries ε g lam R hp hR hχ
  let μ := cutLaw ε g lam R 0
  let P := PinnedFamily Site (2 * n)
  let A := R ^ (n * alphaExp ε - 3 * (n - 1)) / cutChi ε g lam R ^ (2 * n)
  let B := R ^ (-((3 + alphaExp ε) / 2))
  let V := signedCumulant μ (ι := Fin (2 * n))
  let f : (Fin (2 * n) → Site) → ℝ := fun x => ∏ i, q i (scaledSite R (x i))
  let e := pinEquiv (m := 2 * n) (by omega)
  have hfin := finite_product_support hR hq
  have hk (i : Fin (2 * n)) : (unitSource ε R (q i)).support.Finite :=
    (finite_lattice_support hR (hq i)).subset fun x hx hz => hx (by simp [unitSource, hz])
  have hsfin : (fun x => V x * f x).support.Finite :=
    hfin.subset fun x hx hz => hx (mul_eq_zero_of_right _ hz)
  have hs : Summable (fun x => V x * f x) :=
    summable_of_ne_finset_zero (s := hsfin.toFinset) fun x hx => by
      simpa only [Set.Finite.mem_toFinset, Function.mem_support, not_not] using hx
  have he (p : P × Site) : V (e p) = V p.1.1 :=
    Scaled.cumulant_translate hp hR p.1.1 p.2
  have hx (p : P) (x : Site) : f (e (p, x)) = ∏ i, q i (scaledSite R x + scaledSite R (p.1 i)) := by
    simp only [f, e, pinEquiv, Equiv.coe_fn_mk, scaledSite_add, add_comm]
  have hprod : Summable fun p : P × Site => V p.1.1 * f (e p) := by
    refine (hs.comp_injective e.injective).congr fun p => ?_
    simp only [Function.comp_apply, he]
  have hnon (p : P) : 0 ≤ A * V p.1 :=
    mul_nonneg (div_nonneg (Real.rpow_nonneg hR.le _) (pow_nonneg hseries.chi_pos.le _)) ((hseries.shape n hn).1 _)
  have hinner (p : P) :
      ∑' x : Site, V p.1 * f (e (p, x)) =
        V p.1 * ∑' x : Site, ∏ i, q i (scaledSite R x + scaledSite R (p.1 i)) := by
    rw [tsum_mul_left]
    simp only [hx]
  have hsgn (x : Fin (2 * n) → Site) :
      jointCumulant μ (fun i φ => φ (x i)) = (-1) ^ (n - 1) * V x := by
    simp only [V, signedCumulant, Fintype.card_fin, Nat.mul_div_cancel_left _ (by decide : 0 < 2), ← mul_assoc, ← pow_add]
    rw [show (n - 1 + (n - 1)) = 2 * (n - 1) by omega, pow_mul]
    norm_num
  have hsum : runningWDeriv ε g lam R 0 q =
      (-1) ^ (n - 1) * B ^ (2 * n) * ∑' p : P, V p.1 *
        ∑' x : Site, ∏ i, q i (scaledSite R x + scaledSite R (p.1 i)) := by
    have hz : unitSource ε R 0 = 0 := by ext x; simp [unitSource]
    rw [runningWDeriv, hz, pairing_expansion hμ _ hk]
    calc
      _ = ∑' x : Fin (2 * n) → Site, ((-1) ^ (n - 1) * B ^ (2 * n)) * (V x * f x) := by
        refine tsum_congr fun x => ?_
        rw [show (jointCumulant (cutLaw ε g lam R 0) fun i φ => φ (x i)) =
          (-1) ^ (n - 1) * V x from hsgn x]
        simp only [unitSource, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, f, B]
        ring
      _ = _ := by
        rw [tsum_mul_left, ← e.tsum_eq]
        congr 1
        calc
          _ = ∑' p : P × Site, V p.1.1 * f (e p) := tsum_congr fun p => by rw [he]
          _ = _ := by
            rw [hprod.tsum_prod']
            · exact tsum_congr hinner
            · intro p
              exact hprod.comp_injective (fun x y h => (Prod.mk.inj h).2)
  let F : (Fin (2 * n) → Space) → ℝ := fun z =>
    R ^ (-3 : ℝ) * ∑' x : Site, ∏ i, q i (scaledSite R x + z i)
  have hF (p : P) : F (fun i => scaledSite R (p.1 i)) =
      R ^ (-3 : ℝ) * ∑' x : Site, f (e (p, x)) := by simp only [F, hx]
  have hsumF : Summable fun p : P => A * V p.1 * ‖F (fun i => scaledSite R (p.1 i))‖ := by
    have h := hprod.prod
    simp only [tsum_mul_left] at h
    refine ((h.norm).mul_left (A * R ^ (-3 : ℝ))).congr fun p => ?_
    rw [hF, norm_mul, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hR.le _),
      Real.norm_of_nonneg ((hseries.shape n hn).1 _)]
    ring
  have hI : Integrable F (runningShape ε g lam R n) := by
    unfold runningShape
    apply integrable_sum_dirac (fun _ => ENNReal.ofReal_ne_top)
    refine hsumF.congr fun p => ?_
    change A * V p.1 * _ = (ENNReal.ofReal (A * V p.1)).toReal * _
    rw [ENNReal.toReal_ofReal (hnon p)]
  rw [hsum]
  change _ = _ * (∫ z, F z ∂runningShape ε g lam R n)
  rw [runningShape] at hI ⊢
  rw [integral_sum_measure hI]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul, hF]
  simp_rw [hx]
  have hfactor := shape_scalar (n := n) (ε := ε) hR hseries.chi_pos
  rw [← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun p => ?_
  change _ = (-1) ^ (n - 1) * scaledChi ε g lam R ^ (2 * n) *
    ((ENNReal.ofReal (A * V p.1)).toReal * (R ^ (-3 : ℝ) *
      ∑' x : Site, ∏ i, q i (scaledSite R x + scaledSite R (p.1 i))))
  rw [ENNReal.toReal_ofReal (hnon p)]
  rw [show B ^ (2 * n) = scaledChi ε g lam R ^ (2 * n) * A * R ^ (-3 : ℝ) from hfactor.symm]
  ring

end Phi44Eps.Proofs.ZeroSourceForm
