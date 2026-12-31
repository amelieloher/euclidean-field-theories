module

public import Phi44.Defs.S1011.Chains

/-! A uniform star bound for Wick products of degree at most four
(paper line 3453). -/

open Finset
open scoped ContDiff

namespace Phi44.Proofs

variable {X : Type*} [Fintype X]

private def wickBound (B : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | d + 2 => 2 * wickBound B (d + 1) + (d + 1 : ℕ) * B * wickBound B d

private theorem wickBound_pos {B : ℝ} (hB : 0 ≤ B) : ∀ d, 0 < wickBound B d
  | 0 => by simp [wickBound]
  | 1 => by simp [wickBound]
  | d + 2 => by
    rw [wickBound]
    exact add_pos_of_pos_of_nonneg (mul_pos two_pos (wickBound_pos hB (d + 1)))
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hB) (wickBound_pos hB d).le)

private theorem wick_smooth (Cv : X → X → ℝ) :
    ∀ d (xs : Fin d → X), ContDiff ℝ ∞ (wickProduct Cv d xs)
  | 0, _ => contDiff_const
  | 1, xs => contDiff_apply ℝ ℝ (xs 0)
  | d + 2, xs => by
    have h₁ := (contDiff_apply ℝ ℝ (xs 0) : ContDiff ℝ ∞ (fun φ : X → ℝ => φ (xs 0))).mul
      (wick_smooth Cv (d + 1) (Fin.tail xs))
    have h₂ : ContDiff ℝ ∞ (fun φ => ∑ j : Fin (d + 1),
        Cv (xs 0) (Fin.tail xs j) * wickProduct Cv d (Fin.removeNth j (Fin.tail xs)) φ) :=
      ContDiff.sum fun j _ => contDiff_const.mul (wick_smooth Cv d _)
    exact h₁.sub h₂

private theorem wick_derivative (Cv : X → X → ℝ) (d : ℕ) (xs : Fin (d + 2) → X)
    (φ v : X → ℝ) :
    fderiv ℝ (wickProduct Cv (d + 2) xs) φ v =
      (v (xs 0) * wickProduct Cv (d + 1) (Fin.tail xs) φ +
        φ (xs 0) * fderiv ℝ (wickProduct Cv (d + 1) (Fin.tail xs)) φ v) -
      ∑ j : Fin (d + 1), Cv (xs 0) (Fin.tail xs j) *
        fderiv ℝ (wickProduct Cv d (Fin.removeNth j (Fin.tail xs))) φ v := by
  let G := wickProduct Cv (d + 1) (Fin.tail xs)
  let W (j : Fin (d + 1)) := wickProduct Cv d (Fin.removeNth j (Fin.tail xs))
  let a (j : Fin (d + 1)) := Cv (xs 0) (Fin.tail xs j)
  have hG := ((wick_smooth Cv (d + 1) (Fin.tail xs)).differentiable (by simp) φ).hasFDerivAt
  have hW (j : Fin (d + 1)) := ((wick_smooth Cv d (Fin.removeNth j (Fin.tail xs))).differentiable
    (by simp) φ).hasFDerivAt
  have hsum : HasFDerivAt (fun ψ => ∑ j, a j * W j ψ)
      (∑ j, a j • fderiv ℝ (W j) φ) φ :=
    HasFDerivAt.fun_sum fun j _ => (hW j).const_mul (a j)
  have hh := ((hasFDerivAt_apply (xs 0) φ).mul hG).sub hsum
  change fderiv ℝ ((fun ψ : X → ℝ => ψ (xs 0)) *
    wickProduct Cv (d + 1) (Fin.tail xs) - fun ψ => ∑ j, a j * W j ψ) φ v = _
  rw [hh.fderiv]
  simp only [sub_apply, add_apply, smul_apply, _root_.sum_apply, smul_eq_mul]
  change φ (xs 0) * fderiv ℝ G φ v + G φ * v (xs 0) - _ = _
  ring

private theorem wick_value_derivative (Cv : X → X → ℝ) {B R t : ℝ}
    (hB : 0 ≤ B) (hCv : ∀ x y, |Cv x y| ≤ B) (hR : 1 ≤ R) (ht : 0 ≤ t)
    (φ v : X → ℝ) :
    ∀ d (xs : Fin d → X), (∀ j, |φ (xs j)| ≤ R) → (∀ j, |v (xs j)| ≤ t) →
      |wickProduct Cv d xs φ| ≤ wickBound B d * R ^ d ∧
      |fderiv ℝ (wickProduct Cv d xs) φ v| ≤ t * (wickBound B d * R ^ d)
  | 0, _, _, _ => by simp [wickProduct, wickBound, ht]
  | 1, xs, hφ, hv => by
    change |φ (xs 0)| ≤ _ ∧ |fderiv ℝ (fun ψ : X → ℝ => ψ (xs 0)) φ v| ≤ _
    rw [(hasFDerivAt_apply (xs 0) φ).fderiv]
    refine ⟨by simpa only [wickBound, pow_one, one_mul] using hφ 0, ?_⟩
    change |v (xs 0)| ≤ t * (wickBound B 1 * R ^ 1)
    rw [wickBound, pow_one, one_mul]
    exact (hv 0).trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hR ht)
  | d + 2, xs, hφ, hv => by
    have htail := wick_value_derivative Cv hB hCv hR ht φ v (d + 1) (Fin.tail xs)
      (fun j => hφ j.succ) (fun j => hv j.succ)
    have hrem (j : Fin (d + 1)) := wick_value_derivative Cv hB hCv hR ht φ v d
      (Fin.removeNth j (Fin.tail xs)) (fun k => hφ (j.succAbove k).succ)
      (fun k => hv (j.succAbove k).succ)
    have hR₀ : 0 ≤ R := zero_le_one.trans hR
    have hp : R ^ d ≤ R ^ (d + 2) := pow_le_pow_right₀ hR (by omega)
    have hs : wickBound B d * R ^ d ≤ wickBound B d * R ^ (d + 2) :=
      mul_le_mul_of_nonneg_left hp (wickBound_pos hB d).le
    have hv₁ : |φ (xs 0) * wickProduct Cv (d + 1) (Fin.tail xs) φ| ≤
        wickBound B (d + 1) * R ^ (d + 2) := by
      rw [abs_mul]
      calc
        _ ≤ R * (wickBound B (d + 1) * R ^ (d + 1)) :=
          mul_le_mul (hφ 0) htail.1 (abs_nonneg _) hR₀
        _ = _ := by rw [pow_succ R (d + 1)]; ring
    have hv₂ : |∑ j : Fin (d + 1),
          Cv (xs 0) (Fin.tail xs j) * wickProduct Cv d (Fin.removeNth j (Fin.tail xs)) φ| ≤
        (d + 1 : ℕ) * (B * (wickBound B d * R ^ (d + 2))) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _j : Fin (d + 1), B * (wickBound B d * R ^ (d + 2)) := by
          refine sum_le_sum fun j _ => ?_
          rw [abs_mul]
          exact mul_le_mul (hCv _ _) ((hrem j).1.trans hs) (abs_nonneg _) hB
        _ = _ := by simp
    have hd₁ : |v (xs 0) * wickProduct Cv (d + 1) (Fin.tail xs) φ| ≤
        t * (wickBound B (d + 1) * R ^ (d + 2)) := by
      rw [abs_mul]
      exact (mul_le_mul (hv 0) htail.1 (abs_nonneg _) ht).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (by omega))
          (wickBound_pos hB _).le) ht)
    have hd₂ : |φ (xs 0) * fderiv ℝ (wickProduct Cv (d + 1) (Fin.tail xs)) φ v| ≤
        t * (wickBound B (d + 1) * R ^ (d + 2)) := by
      rw [abs_mul]
      calc
        _ ≤ R * (t * (wickBound B (d + 1) * R ^ (d + 1))) :=
          mul_le_mul (hφ 0) htail.2 (abs_nonneg _) hR₀
        _ = _ := by rw [pow_succ R (d + 1)]; ring
    have hd₃ : |∑ j : Fin (d + 1), Cv (xs 0) (Fin.tail xs j) *
          fderiv ℝ (wickProduct Cv d (Fin.removeNth j (Fin.tail xs))) φ v| ≤
        (d + 1 : ℕ) * (B * (t * (wickBound B d * R ^ (d + 2)))) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _j : Fin (d + 1), B * (t * (wickBound B d * R ^ (d + 2))) := by
          refine sum_le_sum fun j _ => ?_
          rw [abs_mul]
          exact mul_le_mul (hCv _ _) ((hrem j).2.trans (mul_le_mul_of_nonneg_left hs ht))
            (abs_nonneg _) hB
        _ = _ := by simp
    constructor
    · rw [wickProduct, wickBound]
      refine (abs_sub _ _).trans ((add_le_add hv₁ hv₂).trans ?_)
      nlinarith only [show wickBound B (d + 1) * R ^ (d + 2) ≥ 0 from
          mul_nonneg (wickBound_pos hB _).le (pow_nonneg hR₀ _)]
    · rw [wick_derivative, wickBound]
      exact (abs_sub _ _).trans (((add_le_add (abs_add_le ..) le_rfl).trans
        (add_le_add (add_le_add hd₁ hd₂) hd₃)).trans (by ring_nf; rfl))

/-- The star weight of a Wick product of degree at most four is bounded uniformly in the sites. -/
public theorem chains_wick_star_bound (B : ℝ) (hB : 0 ≤ B) :
    ∃ C > (0 : ℝ), ∀ (X : Type*) [Fintype X] [DecidableEq X],
      ∀ (Cv : X → X → ℝ), (∀ x y, |Cv x y| ≤ B) →
      ∀ d ≤ 4, ∀ xs : Fin d → X, ∃ f : X → X → ℝ,
        IsStarBound (wickProduct Cv d xs) f ∧ starSum f ≤ C := by
  let C := ∑ d ∈ range 5, 16 * wickBound B d
  have hC (d : ℕ) (hd : d ≤ 4) : 16 * wickBound B d ≤ C :=
    single_le_sum (f := fun d => 16 * wickBound B d)
      (fun j _ => mul_nonneg (by norm_num) (wickBound_pos hB j).le) (mem_range.mpr (by omega))
  refine ⟨C, (mul_pos (by norm_num) (wickBound_pos hB 0)).trans_le (hC 0 (by omega)), ?_⟩
  intro X _ _ Cv hCv d hd xs
  classical
  by_cases hd₀ : d = 0
  · subst d
    refine ⟨fun _ _ => 0, ⟨contDiff_const, by simp, ?_⟩, ?_⟩
    · simp [wickProduct, sitePartial]
    · simpa [starSum] using ((mul_pos (by norm_num) (wickBound_pos hB 0)).trans_le
        (hC 0 (by omega))).le
  let S := univ.image xs
  let K := wickBound B d
  have hK : 0 < K := wickBound_pos hB d
  have hS (j : Fin d) : xs j ∈ S := mem_image_of_mem xs (mem_univ j)
  have hSN : S.Nonempty := ⟨xs ⟨0, by omega⟩, hS _⟩
  let f (x z : X) := if x ∈ S then if z ∈ S then K else 0 else 0
  refine ⟨f, ⟨(wick_smooth Cv d xs).of_le (by simp), ?_, ?_⟩, ?_⟩
  · intro x z
    dsimp [f]
    split_ifs <;> first | exact hK.le | exact le_rfl
  · intro x φ
    obtain ⟨z, hz, hmax⟩ := S.exists_max_image (fun u => |φ u|) hSN
    let R := Real.exp |φ z|
    have hR : 1 ≤ R := Real.one_le_exp (abs_nonneg _)
    have hφ (j : Fin d) : |φ (xs j)| ≤ R :=
      (hmax _ (hS j)).trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    let t : ℝ := if x ∈ S then 1 else 0
    have ht : 0 ≤ t := by dsimp [t]; split_ifs <;> norm_num
    have hv (j : Fin d) : |(Pi.single x 1 : X → ℝ) (xs j)| ≤ t := by
      by_cases hxj : xs j = x
      · have hx : x ∈ S := hxj ▸ hS j
        simp [hxj, t, hx]
      · simpa [Pi.single_eq_of_ne hxj] using ht
    have hh := (wick_value_derivative Cv hB hCv hR ht φ (Pi.single x 1) d xs hφ hv).2
    change |sitePartial x (wickProduct Cv d xs) φ| ≤ t * (K * R ^ d) at hh
    by_cases hx : x ∈ S
    · have hpow : R ^ d ≤ Real.exp (4 * |φ z|) := by
        apply (pow_le_pow_right₀ hR hd).trans
        rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.exp_nat_mul]
      have hsum : f x z * Real.exp (4 * |φ z|) ≤ ∑ u, f x u * Real.exp (4 * |φ u|) :=
        single_le_sum (f := fun u => f x u * Real.exp (4 * |φ u|))
          (fun u _ => mul_nonneg (by dsimp [f]; split_ifs <;> positivity)
          (Real.exp_nonneg _)) (mem_univ z)
      have hh' : |sitePartial x (wickProduct Cv d xs) φ| ≤ K * R ^ d := by
        simpa [t, hx] using hh
      exact hh'.trans ((mul_le_mul_of_nonneg_left hpow hK.le).trans (by
        simpa only [f, ite_eq_left hx, ite_eq_left hz] using hsum))
    · have hh' : |sitePartial x (wickProduct Cv d xs) φ| ≤ 0 := by
        simpa [t, hx] using hh
      simpa [f, hx] using hh'
  · have hcard : S.card ≤ d := (card_image_le (s := (univ : Finset (Fin d)))).trans (by simp)
    have hcard' : (S.card : ℝ) ≤ 4 := by exact_mod_cast hcard.trans hd
    have he : starSum f = (S.card : ℝ) * ((S.card : ℝ) * K) := by
      simp [starSum, f]
    rw [he]
    calc
      _ ≤ 4 * (4 * K) := mul_le_mul hcard' (mul_le_mul_of_nonneg_right hcard' hK.le)
        (by positivity) (by norm_num)
      _ = 16 * wickBound B d := by dsimp [K]; ring
      _ ≤ C := hC d hd

end Phi44.Proofs
