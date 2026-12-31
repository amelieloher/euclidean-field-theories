module

public import Phi44.Defs.S7.ReferenceZ4
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Phi44.Proofs.Foundations.S7.RefZ4.MeanRows
import Phi44.Proofs.Foundations.S7.RefZ4.Aliases
import Phi44.Proofs.Foundations.S7.RefZ4.Integrability
import Phi44.Proofs.Foundations.S7.RefZ4.FourierRows
import Phi44.Proofs.Foundations.S7.RefZ4.LinkRows
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Composition of the reference chain on `ℤ⁴`

At every step, a summable row can be contracted with the uniformly summable
one-step rows. Expanding that row's Fourier series on the next alias family
multiplies the successive symbols as in lines 608 and 675.
-/

open MeasureTheory Complex
open scoped ComplexConjugate

namespace Phi44.Proofs

private theorem box_eq : momentumBox = brillouinZone := by
  rw [momentumBox, brillouinZone, Set.pi_univ_Icc]

private theorem ae_box_nonzero :
    ∀ᵐ q ∂volume.restrict momentumBox, q ∈ momentumBox ∧ q ≠ (0 : Fin 4 → ℝ) := by
  have hn : ∀ᵐ q ∂(volume : Measure (Fin 4 → ℝ)), q ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_eq_eq_singleton] using
      measure_singleton (μ := (volume : Measure (Fin 4 → ℝ))) (0 : Fin 4 → ℝ)
  have hm : MeasurableSet momentumBox := (isCompact_univ_pi fun _ => isCompact_Icc).measurableSet
  filter_upwards [self_mem_ae_restrict (μ := volume) hm, ae_restrict_of_ae hn] with q hq hq₀
  exact ⟨hq, hq₀⟩

private theorem next_mass_mem (b : ℕ) [NeZero b] {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) ((b : ℝ) ^ 2)⁻¹) :
    t ∈ Set.Icc (0 : ℝ) 1 ∧ (b : ℝ) ^ 2 * t ∈ Set.Icc (0 : ℝ) 1 := by
  have hb₀ : 0 < (b : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr (NeZero.pos b)) _
  have hb₁ : (1 : ℝ) ≤ (b : ℝ) ^ 2 :=
    one_le_pow₀ (Nat.one_le_cast_iff_ne_zero.mpr (NeZero.ne b))
  exact ⟨⟨ht.1, ht.2.trans (inv_le_one_of_one_le₀ hb₁)⟩,
    ⟨mul_nonneg hb₀.le ht.1, (mul_le_mul_of_nonneg_left ht.2 hb₀.le).trans_eq (mul_inv_cancel₀ hb₀.ne')⟩⟩

private theorem uniform_linkRow (b : ℕ) [NeZero b] (m : ℕ) (ν t : ℝ) :
    ∃ B : ℝ, ∀ z : Site, (∑' y : Site, ‖refJZ4 b m ν t z y‖) ≤ B := by
  let L (k : Fin 4 → Fin b) := ∑' y : Site, ‖refJZ4 b m ν t (fun j => (k j : ℕ)) y‖
  refine ⟨∑ k, L k, fun z => ?_⟩
  let r (j : Fin 4) : Fin b :=
    ⟨(z j % (b : ℤ)).toNat, by
      have hp : (0 : ℤ) < b := Int.natCast_pos.mpr (NeZero.pos b)
      have hl := Int.emod_lt_of_pos (z j) hp
      omega⟩
  let v (j : Fin 4) := z j / (b : ℤ)
  have hz (j) : z j = (r j : ℕ) + (b : ℤ) * v j := by
    have hr : ((r j : ℕ) : ℤ) = z j % (b : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr (NeZero.ne b)))
    rw [hr, add_comm]
    exact (Int.mul_ediv_add_emod _ _).symm
  have hrow (y : Site) : refJZ4 b m ν t z (y + v) =
      refJZ4 b m ν t (fun j => (r j : ℕ)) y := by
    unfold refJZ4
    congr 1
    apply setIntegral_congr_fun (isCompact_univ_pi fun _ => isCompact_Icc).measurableSet
    intro q _
    apply Finset.sum_congr rfl
    intro k _
    congr 2
    exact Finset.sum_congr rfl fun j _ => by
      rw [hz j, Pi.add_apply]
      push_cast
      ring
  have hL : (∑' y : Site, ‖refJZ4 b m ν t z y‖) = L r := by
    rw [← (Equiv.addRight v).tsum_eq (fun y : Site => ‖refJZ4 b m ν t z y‖)]
    simp only [Equiv.coe_addRight, hrow, L]
  rw [hL]
  exact Finset.single_le_sum (f := L) (fun k _ => tsum_nonneg fun _ => norm_nonneg _)
    (Finset.mem_univ r)

private theorem diagonal_meanRow (b : ℕ) [NeZero b] (m : ℕ) {ν t : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : 0 ≤ t) (x : Site) {q : Fin 4 → ℝ}
    (hq : q ∈ momentumBox) (hq₀ : q ≠ 0) :
    referenceChainMeanRow b m m ν t x q = exp (momentumDot q x * I) := by
  have hp (k : Fin 4 → Fin 1) : aliasMomentum 1 q k = q := by
    funext j
    simp [aliasMomentum]
  have hF (v : ℝ) : aliasFactor 1 v = 1 := by
    unfold aliasFactor
    simp only [Nat.cast_one, one_mul]
    split_ifs with h
    · exact div_self ((Real.sin_eq_zero_iff_cos_eq.mp h).elim
        (fun h => h ▸ one_ne_zero) (fun h => h ▸ neg_ne_zero.mpr one_ne_zero))
    · exact div_self h
  have hc : refSymbol b m ν t q ≠ 0 := by
    simpa only [hp] using referenceChain_refSymbolAlias_ne_zero m hν.1 ht hq hq₀
      (0 : Fin 4 → Fin 1)
  have H (s : ℕ) (hs : s = 1) :
      (∑ k : Fin 4 → Fin s,
        ((aliasF s q k * refSymbol b m ν t (aliasMomentum s q k) / refSymbol b m ν t q : ℝ) : ℂ) *
          exp (momentumDot (aliasMomentum s q k) x * I)) = exp (momentumDot q x * I) := by
    subst s
    simp [hp, hF, hc, aliasF]
  unfold referenceChainMeanRow condMeanSymbol
  simp only [Nat.sub_self, pow_zero, inv_one, one_pow, one_mul, div_one]
  exact H _ (by simp)

private theorem delta_hasSum (x : Site) (q : Fin 4 → ℝ) :
    HasSum (fun z : Site => ((if z = x then (1 : ℝ) else 0) : ℂ) * exp (momentumDot q z * I))
      (exp (momentumDot q x * I)) := by
  classical
  refine (hasSum_ite_eq x (exp (momentumDot q x * I))).congr_fun fun z => ?_
  by_cases hz : z = x <;> simp [hz]

private theorem diagonal_mean_hasSum (b : ℕ) [NeZero b] (m : ℕ) {ν t : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : Site) :
    Summable (fun z : Site => ‖(condMeanZ4 b m m ν t x z : ℂ)‖) ∧
      ∀ᵐ q ∂volume.restrict momentumBox,
        HasSum (fun z : Site => (condMeanZ4 b m m ν t x z : ℂ) * exp (momentumDot q z * I))
          (referenceChainMeanRow b m m ν t x q) := by
  classical
  let K (z : Site) : ℂ := if z = x then 1 else 0
  let F := referenceChainMeanRow b m m ν t x
  have hs : Summable (fun z => ‖K z‖) := by
    simpa [K, apply_ite] using (hasSum_ite_eq x (1 : ℝ)).summable
  have hh : ∀ᵐ q ∂volume.restrict momentumBox, HasSum (fun z => K z * exp (momentumDot q z * I)) (F q) := by
    filter_upwards [ae_box_nonzero] with q hq
    simpa [F, K, apply_ite, diagonal_meanRow b m hν ht.1 x hq.1 hq.2] using delta_hasSum x q
  have he (z : Site) : (condMeanZ4 b m m ν t x z : ℂ) = K z := by
    have hc := referenceChain_readRowCoeff K F hs (by rwa [← box_eq]) z
    have hr := congrArg Complex.re hc
    rw [referenceChain_meanRowCoeff b m m le_rfl hν ht] at hr
    apply Complex.ext
    · exact hr
    · by_cases h : z = x <;> simp [K, h]
  simpa only [he] using And.intro hs hh

private theorem nested_row_symbol (b : ℕ) [NeZero b] (hb : Odd b)
    (i m : ℕ) (hi : i ≤ m) {ν t : ℝ} (hν : 1 / 2 ≤ ν) (ht : 0 ≤ t) (x : Site)
    {q : Fin 4 → ℝ} (hq : q ∈ momentumBox) (hq₀ : q ≠ 0) :
    (b : ℂ)⁻¹ * (∑ k : Fin 4 → Fin b, (linkSymbol b m ν t q k : ℂ) *
        referenceChainMeanRow b i m ν t x (aliasMomentum b q k)) =
      referenceChainMeanRow b i (m + 1) ν ((b : ℝ) ^ 2 * t) x q := by
  let s := b ^ (m - i)
  let e := referenceChainFoldAliases b i m hi
  unfold referenceChainMeanRow
  have h (k : Fin 4 → Fin b) (l : Fin 4 → Fin s) :=
    referenceChain_nestedMeanSymbol b hb i m hi ν t q k l
      (referenceChain_refSymbolAlias_ne_zero m hν ht hq hq₀ k)
  let F (z : Fin 4 → Fin (b ^ (m + 1 - i))) :=
    (condMeanSymbol b i (m + 1) ν ((b : ℝ) ^ 2 * t) q z : ℂ) *
      exp (momentumDot (aliasMomentum (b ^ (m + 1 - i)) q z) x * I)
  have hf : (∑ z, F z) = ∑ k : Fin 4 → Fin b, ∑ l : Fin 4 → Fin s, F (e (k, l)) := by
    rw [← e.sum_comp F]
    exact Fintype.sum_prod_type _
  change _ = _ * (∑ z, F z)
  rw [hf]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  dsimp only [F, e]
  rw [referenceChain_nestedMomentum b i m hi, h]
  push_cast
  have hb₀ : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne b)
  rw [show m + 1 - i = m - i + 1 by omega, pow_succ (b : ℂ) (m - i), mul_inv, mul_pow]
  field_simp [hb₀]

private theorem compose_step (b : ℕ) [NeZero b] (hb : Odd b) (i m : ℕ) (hi : i ≤ m) {ν t : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Icc (0 : ℝ) ((b : ℝ) ^ 2)⁻¹) (x : Site)
    (hK : Summable (fun z : Site => ‖(condMeanZ4 b i m ν t x z : ℂ)‖))
    (hrow : ∀ᵐ q ∂volume.restrict momentumBox,
      HasSum (fun z : Site => (condMeanZ4 b i m ν t x z : ℂ) * exp (momentumDot q z * I))
        (referenceChainMeanRow b i m ν t x q)) :
    (∀ y : Site, HasSum (fun z : Site => condMeanZ4 b i m ν t x z * refJZ4 b m ν t z y)
      (condMeanZ4 b i (m + 1) ν ((b : ℝ) ^ 2 * t) x y)) ∧
    Summable (fun y : Site => ‖(condMeanZ4 b i (m + 1) ν ((b : ℝ) ^ 2 * t) x y : ℂ)‖) ∧
      ∀ᵐ q ∂volume.restrict momentumBox,
        HasSum (fun y : Site => (condMeanZ4 b i (m + 1) ν ((b : ℝ) ^ 2 * t) x y : ℂ) *
          exp (momentumDot q y * I))
          (referenceChainMeanRow b i (m + 1) ν ((b : ℝ) ^ 2 * t) x q) := by
  let K (z : Site) : ℂ := condMeanZ4 b i m ν t x z
  let L (z y : Site) : ℂ := refJZ4 b m ν t z y
  let P (p : Site × Site) := K p.1 * L p.1 p.2
  let J (y : Site) := ∑' z : Site, P (z, y)
  let M := referenceChainMeanRow b i (m + 1) ν ((b : ℝ) ^ 2 * t) x
  obtain ⟨ht₀, ht₁⟩ := next_mass_mem b ht
  have hL (z : Site) : Summable (fun y : Site => ‖L z y‖) := by
    simpa only [L, Complex.norm_real] using (referenceChain_hasSum_linkRow b hb m hν ht₀ z).1
  obtain ⟨B, hB⟩ := uniform_linkRow b m ν t
  have hP : Summable (fun p : Site × Site => ‖P p‖) := by
    apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
    simp only [P, norm_mul, tsum_mul_left]
    exact ⟨fun z => (hL z).mul_left _, (hK.mul_right B).of_nonneg_of_le
      (fun z => mul_nonneg (norm_nonneg _) (tsum_nonneg fun _ => norm_nonneg _))
      (fun z => mul_le_mul_of_nonneg_left (by simpa only [L, Complex.norm_real] using hB z) (norm_nonneg _))⟩
  have hcol (y : Site) : Summable (fun z : Site => P (z, y)) :=
    (hP.prod_symm.prod_factor y).of_norm
  have hJ : Summable (fun y : Site => ‖J y‖) := by
    have hs := (summable_prod_of_nonneg (fun p : Site × Site => norm_nonneg (P (p.2, p.1)))).mp hP.prod_symm
    exact hs.2.of_nonneg_of_le (fun _ => norm_nonneg _) (fun y => norm_tsum_le_tsum_norm (hs.1 y))
  have hFourier : ∀ᵐ q ∂volume.restrict momentumBox,
      HasSum (fun y : Site => J y * exp (momentumDot q y * I)) (M q) := by
    have hl := ae_all_iff.mpr fun z : Site => (referenceChain_hasSum_linkRow b hb m hν ht₀ z).2
    have hk := referenceChain_meanRow_at_alias b hb i m ν t x hrow
    filter_upwards [ae_box_nonzero, hl, hk] with q hq hqL hqK
    let E (y : Site) := exp (momentumDot q y * I)
    let Q (p : Site × Site) := P p * E p.2
    have hQ : Summable Q := Summable.of_norm (by simpa only [Q, E, norm_mul, norm_exp_ofReal_mul_I, mul_one] using hP)
    have hZ : HasSum (fun z : Site => K z * referenceChainLinkRow b m ν t z q) (M q) := by
      dsimp only [M]
      rw [← nested_row_symbol b hb i m hi hν.1 ht.1 x hq.1 hq.2]
      have hkterm (k : Fin 4 → Fin b) :=
        (hqK k).mul_left (linkSymbol b m ν t q k : ℂ)
      have hh := (hasSum_sum (s := Finset.univ) fun k _ => hkterm k).mul_left ((b : ℂ)⁻¹)
      refine hh.congr_fun fun z => ?_
      unfold referenceChainLinkRow
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hfirst : HasSum (fun z : Site => K z * referenceChainLinkRow b m ν t z q) (∑' p, Q p) :=
      hQ.hasSum.prod_fiberwise fun z => by
        simpa only [Q, P, E, mul_assoc] using (hqL z).mul_left (K z)
    have hsecond : HasSum (fun y : Site => J y * E y) (∑' p, Q p) := by
      have hh := (Equiv.prodComm Site Site).hasSum_iff.mpr hQ.hasSum
      exact hh.prod_fiberwise fun y => (hcol y).hasSum.mul_right (E y)
    exact (hfirst.unique hZ) ▸ hsecond
  have he (y : Site) : J y = (condMeanZ4 b i (m + 1) ν ((b : ℝ) ^ 2 * t) x y : ℂ) := by
    have hc := referenceChain_readRowCoeff J M hJ (by rwa [← box_eq]) y
    have hre := congrArg Complex.re hc
    rw [referenceChain_meanRowCoeff b i (m + 1) (hi.trans (Nat.le_succ m)) hν ht₁] at hre
    apply Complex.ext hre.symm
    have hreal : conj (J y) = J y := by
      have hs := Complex.conjCLE.toContinuousLinearMap.hasSum (hcol y).hasSum
      change HasSum (fun z => conj (P (z, y))) (conj (J y)) at hs
      simp only [P, K, L, map_mul, conj_ofReal] at hs
      exact hs.unique (hcol y).hasSum
    have hi' := congrArg Complex.im hreal
    simp only [Complex.conj_im] at hi'
    rw [Complex.ofReal_im]
    linarith only [hi']
  refine ⟨fun y => ?_, ?_⟩
  · have hh := Complex.reCLM.hasSum (hcol y).hasSum
    change HasSum (fun z => (P (z, y)).re) (J y).re at hh
    simpa only [P, K, L, ← Complex.ofReal_mul, Complex.ofReal_re, he] using hh
  · simpa only [he] using And.intro hJ hFourier

private theorem meanRows (b : ℕ) [NeZero b] (hb : Odd b) (m : ℕ) :
    ∀ (i : ℕ), i ≤ m → ∀ {ν t : ℝ}, ν ∈ Set.Icc (1 / 2 : ℝ) 2 → t ∈ Set.Icc (0 : ℝ) 1 →
      ∀ x : Site, Summable (fun y : Site => ‖(condMeanZ4 b i m ν t x y : ℂ)‖) ∧
        ∀ᵐ q ∂volume.restrict momentumBox,
          HasSum (fun y : Site => (condMeanZ4 b i m ν t x y : ℂ) * exp (momentumDot q y * I))
            (referenceChainMeanRow b i m ν t x q) := by
  induction m with
  | zero =>
    intro i hi ν t hν ht x
    have h : i = 0 := by omega
    subst i
    exact diagonal_mean_hasSum b 0 hν ht x
  | succ m ih =>
    intro i hi ν t hν ht x
    by_cases h : i = m + 1
    · subst i
      exact diagonal_mean_hasSum b (m + 1) hν ht x
    · have hi' : i ≤ m := by omega
      let u := t / (b : ℝ) ^ 2
      have hb₀ : 0 < (b : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr (NeZero.pos b)) _
      have hu : u ∈ Set.Icc (0 : ℝ) ((b : ℝ) ^ 2)⁻¹ :=
        ⟨div_nonneg ht.1 hb₀.le, (div_le_div_of_nonneg_right ht.2 hb₀.le).trans_eq (one_div _)⟩
      obtain ⟨hK, hrow⟩ := ih i hi' hν (next_mass_mem b hu).1 x
      have hem : (b : ℝ) ^ 2 * u = t := by
        rw [mul_comm]
        exact div_mul_cancel₀ _ hb₀.ne'
      simpa only [hem] using (compose_step b hb i m hi' hν hu x hK hrow).2

/-- The absolutely convergent composition of the lattice conditional means. -/
public theorem referenceChain_hasSum_compose (b : ℕ) [NeZero b] (hb : Odd b)
    (i m : ℕ) (hi : i ≤ m) {ν t : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Icc (0 : ℝ) ((b : ℝ) ^ 2)⁻¹) (x y : Site) :
    HasSum (fun z : Site => condMeanZ4 b i m ν t x z * refJZ4 b m ν t z y)
      (condMeanZ4 b i (m + 1) ν ((b : ℝ) ^ 2 * t) x y) := by
  obtain ⟨hK, hrow⟩ := meanRows b hb m i hi hν (next_mass_mem b ht).1 x
  exact (compose_step b hb i m hi hν ht x hK hrow).1 y

end Phi44.Proofs
