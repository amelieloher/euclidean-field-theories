module

public import YMFlow.Lib.Poly.PJ4
public import YMFlow.M2.Proofs.LocalExp.Eval

/-!
# p.local, Step 3 (12:350-354): the algebra of one step

* `stepMap_eq`, `stepMap_natsmul`: `𝒮_{m'}[s,ϱ]P = Σ_{k+j≤n} s^{k+j} ⟨(P∘𝒲)_k⟩_j(ϱ·)`, additive in `P`.
* `step_diff`: `Σ_l s^l 𝒮_{m+i}[s',ϱ']P_{i,l} - Σ_J s^J P_{i+1,J}` is the sum over `l ≤ n`, `k + j ≤ n` of
  `⟨(P_{i,l}∘𝒲)_k⟩_j` with the form of degree `d` multiplied by
  `s^l (s'^{k+j} ϱ'^d - Σ_{r≤n-l} τ_r s^r)`, `τ_r` the Taylor coefficients of `s̃_i^{k+j} ϱ̃_i^d`.
* `avg_bound`: `‖⟨(P∘𝒲)_k⟩_j‖°_{ν'} ≤ C` uniformly in the level.
-/

public section

open Finset
open scoped ENNReal

namespace YMFlow.M2.Proofs.LocalExp

open YMFlow M2 YMFlow.Lib.Poly

variable {N : ℕ} {ε : ℝ} (K : Construction N ε) (H : HaarChart N) {n : ℕ} (Fd : PertFlow K n)

theorem stepMap_eq (m' : ℕ) (s ϱ : ℝ) (P : ZPoly N) :
    stepMap K H n Fd.W m' s ϱ P = ∑ k ∈ range (n + 1), ∑ j ∈ range (n + 1 - k),
      dsc (fun d => s ^ (k + j) * ϱ ^ d) (avgLevel K H n Fd.W m' (compWPoly P k) j) := by
  funext d x
  simp only [stepMap, dsc, Finset.sum_apply]

theorem stepMap_add (hT : TPF N) (hL : M2.FormalZ.PartLin K) {G G' : ZPoly N} {D : ℕ}
    (hG : Good G D) (hG' : Good G' D) (m' : ℕ) (s ϱ : ℝ) :
    stepMap K H n Fd.W m' s ϱ (G + G') = stepMap K H n Fd.W m' s ϱ G + stepMap K H n Fd.W m' s ϱ G' := by
  simp only [stepMap_eq, avg_compW_add K H Fd hT hL hG hG', dsc_add, Finset.sum_add_distrib]

theorem stepMap_natsmul (hT : TPF N) (hL : M2.FormalZ.PartLin K) {G : ZPoly N} {D : ℕ}
    (hG : Good G D) (m' : ℕ) (s ϱ : ℝ) (M : ℕ) :
    stepMap K H n Fd.W m' s ϱ ((M : ℝ) • G) = (M : ℝ) • stepMap K H n Fd.W m' s ϱ G := by
  induction M with
  | zero =>
    have h := stepMap_add K H Fd hT hL (Good.zero D) (Good.zero D) m' s ϱ
    rw [add_zero] at h
    simpa using h
  | succ M ih =>
    push_cast
    rw [add_smul, one_smul, stepMap_add K H Fd hT hL (hG.smul _) hG, ih, add_smul, one_smul]

/-- `Σ_{J≤n} Σ_{l≤J} f(J,l) = Σ_{l≤n} Σ_{r≤n-l} f(l+r,l)`. -/
theorem sum_triangle {M : Type} [AddCommMonoid M] (n : ℕ) (f : ℕ → ℕ → M) :
    ∑ J ∈ range (n + 1), ∑ l ∈ range (J + 1), f J l =
      ∑ l ∈ range (n + 1), ∑ r ∈ range (n + 1 - l), f (l + r) l := by
  rw [Finset.sum_comm' (t' := range (n + 1)) (s' := fun l => Ico l (n + 1))
    (by intro J l; simp only [mem_range, mem_Ico]; omega)]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_Ico_eq_sum_range _ _ _

variable (F : Field ℤ (SU N) → ℝ)

/-- The factor of the form of degree `d` in `step_diff`. -/
@[expose] noncomputable def gfac (a : ℕ → ℕ → ℝ) (m n i : ℕ) (s s' ϱ' : ℝ) (l p d : ℕ) : ℝ :=
  s ^ l * (s' ^ p * ϱ' ^ d - ∑ r ∈ range (n + 1 - l), tau a m n i r p d * s ^ r)

/-- **The algebra of (e.localstep)** (12:350-354). -/
theorem step_diff (m i : ℕ) (s s' ϱ' : ℝ) :
    (∑ l ∈ range (n + 1), s ^ l • stepMap K H n Fd.W (m + i) s' ϱ' (Ploc K H n Fd.W Fd.a m F i l)) -
        ∑ J ∈ range (n + 1), s ^ J • Ploc K H n Fd.W Fd.a m F (i + 1) J =
      ∑ l ∈ range (n + 1), ∑ k ∈ range (n + 1), ∑ j ∈ range (n + 1 - k),
        dsc (gfac Fd.a m n i s s' ϱ' l (k + j))
          (avgLevel K H n Fd.W (m + i) (compWPoly (Ploc K H n Fd.W Fd.a m F i l) k) j) := by
  have h2 : ∑ J ∈ range (n + 1), s ^ J • Ploc K H n Fd.W Fd.a m F (i + 1) J =
      ∑ l ∈ range (n + 1), ∑ r ∈ range (n + 1 - l), s ^ (l + r) •
        stepCoeff K H n Fd.W Fd.a m i r (Ploc K H n Fd.W Fd.a m F i l) := by
    rw [← (Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun r _ => by
      rw [Nat.add_sub_cancel_left] :
      ∑ l ∈ range (n + 1), ∑ r ∈ range (n + 1 - l), s ^ (l + r) •
        stepCoeff K H n Fd.W Fd.a m i (l + r - l) (Ploc K H n Fd.W Fd.a m F i l) = _)]
    rw [← sum_triangle n fun J l => s ^ J •
      stepCoeff K H n Fd.W Fd.a m i (J - l) (Ploc K H n Fd.W Fd.a m F i l)]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [Ploc_succ_sum K H Fd F m i J, Finset.smul_sum]
  rw [h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [stepMap_eq]
  simp only [stepCoeff_eq]
  funext d x
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dsc, gfac]
  have e1 : ∑ r ∈ range (n + 1 - l), s ^ (l + r) * ∑ k ∈ range (n + 1), ∑ j ∈ range (n + 1 - k),
      tau Fd.a m n i r (k + j) d *
        avgLevel K H n Fd.W (m + i) (compWPoly (Ploc K H n Fd.W Fd.a m F i l) k) j d x =
      ∑ k ∈ range (n + 1), ∑ j ∈ range (n + 1 - k), ∑ r ∈ range (n + 1 - l), s ^ (l + r) *
        (tau Fd.a m n i r (k + j) d *
          avgLevel K H n Fd.W (m + i) (compWPoly (Ploc K H n Fd.W Fd.a m F i l) k) j d x) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
  rw [e1, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun r _ => by rw [pow_add]; ring

/-- **The norms of the formal averages** (12:118-121, l.treepoly (i)), uniformly in the level. -/
theorem avg_bound (hT : TPF N) (hB : M2.FormalZ.PartBound K) {ν C : ℝ} (hν : 0 < ν) :
    ∃ ν' Cv : ℝ, 0 < ν' ∧ 0 ≤ Cv ∧ ∀ k ≤ n, ∀ j ≤ n, ∀ (m' : ℕ) (P : ZPoly N), P.DegLE n → P.IsSymm →
      ZPoly.wnorm ν P ≤ ENNReal.ofReal C →
        ZPoly.wnorm ν' (avgLevel K H n Fd.W m' (compWPoly P k) j) ≤ ENNReal.ofReal Cv := by
  obtain ⟨ν', Cv, hν', hCv, h⟩ := exists_uniform (range (n + 1) ×ˢ range (n + 1))
    (fun x ν' Cv => ∀ (m' : ℕ) (P : ZPoly N), P.DegLE n → P.IsSymm →
      ZPoly.wnorm ν P ≤ ENNReal.ofReal C →
        ZPoly.wnorm ν' (avgLevel K H n Fd.W m' (compWPoly P x.1) x.2) ≤ ENNReal.ofReal Cv)
    (fun x ν₁ ν₂ C₁ C₂ _ h12 h21 h m' P h1 h2 h3 =>
      (wnorm_mono h12 _).trans ((h m' P h1 h2 h3).trans (ENNReal.ofReal_le_ofReal h21)))
    (fun x _ => by
      obtain ⟨Ct, hCt, ht⟩ := hT ν hν n x.1
      obtain ⟨ν', Cb, hν', hb⟩ := hB n Fd (n + x.1) x.2 (ν / 2) (by positivity)
      refine ⟨ν', |Cb| * (Ct * |C|), hν', by positivity, fun m' P h1 h2 h3 => ?_⟩
      obtain ⟨-, hdeg, -, hn, -⟩ := ht P h1 h2 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h3)
      refine (hb H m' _ hdeg).trans ?_
      rw [ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_mul hCt]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (le_abs_self _)) (hn.trans
        (mul_le_mul' le_rfl (h3.trans (ENNReal.ofReal_le_ofReal (le_abs_self _))))))
  exact ⟨ν', Cv, hν', hCv, fun k hk j hj => h (k, j) (by simp; omega)⟩

theorem nsmul_ofReal_le {c n : ℕ} (hc : c ≤ n + 1) (x : ℝ) :
    c • ENNReal.ofReal x ≤ ENNReal.ofReal (((n : ℝ) + 1) * x) := by
  rw [nsmul_eq_mul, ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by exact_mod_cast hc)) le_rfl

/-- The norm, the degree and the symmetry of the difference in `step_diff`: if every factor is at most `B`
for `d ≤ 2n`, its norm is at most `(n+1)^3 B C`. -/
theorem diff_bound (hT : TPF N) (hA : M2.FormalZ.PartAlg K) {ν ν' Cv B : ℝ}
    (hB0 : 0 ≤ B) (hCv : 0 ≤ Cv) (m' : ℕ) (P : ℕ → ZPoly N) (g : ℕ → ℕ → ℕ → ℝ) (hν : 0 < ν)
    (hP : ∀ l ≤ n, (P l).DegLE l ∧ (P l).IsSymm ∧ ZPoly.wnorm ν (P l) ≠ ⊤)
    (hg : ∀ l ≤ n, ∀ p ≤ n, ∀ d ≤ 2 * n, |g l p d| ≤ B)
    (hV : ∀ l ≤ n, ∀ k ≤ n, ∀ j ≤ n,
      ZPoly.wnorm ν' (avgLevel K H n Fd.W m' (compWPoly (P l) k) j) ≤ ENNReal.ofReal Cv) :
    let Δ : ZPoly N := ∑ l ∈ range (n + 1), ∑ k ∈ range (n + 1), ∑ j ∈ range (n + 1 - k),
      dsc (g l (k + j)) (avgLevel K H n Fd.W m' (compWPoly (P l) k) j)
    Δ.DegLE (2 * n) ∧ Δ.IsSymm ∧ ZPoly.wnorm ν' Δ ≤ ENNReal.ofReal (((n : ℝ) + 1) ^ 3 * (B * Cv)) := by
  intro Δ
  have hdeg : ∀ l ≤ n, ∀ k j, k + j ≤ n →
      (avgLevel K H n Fd.W m' (compWPoly (P l) k) j).DegLE (2 * n) := fun l hl k j hkj => by
    obtain ⟨h1, h2, h3⟩ := hP l hl
    obtain ⟨C, hC, ht⟩ := hT ν hν l k
    obtain ⟨-, hd, -⟩ := ht (P l) h1 h2 h3
    have := (hA Fd.c Fd.Cj n Fd.W H m' (compWPoly (P l) k) (l + k) j).1 hd
    exact fun d hd => this d (by omega)
  have hsym : ∀ l k j, (avgLevel K H n Fd.W m' (compWPoly (P l) k) j).IsSymm := fun l k j =>
    (hA Fd.c Fd.Cj n Fd.W H m' (compWPoly (P l) k) 0 j).2.2.2
  refine ⟨fun d hd => ?_, fun d s σ => ?_, ?_⟩
  · simp only [Δ, Finset.sum_apply]
    refine Finset.sum_eq_zero fun l hl => Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun j hj => ?_
    simp only [mem_range] at hl hk hj
    exact dsc_degLE (hdeg l (by omega) k j (by omega)) d hd
  · simp only [Δ, Finset.sum_apply]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
      dsc_symm (hsym l k j) d s σ
  · have hterm : ∀ l ∈ range (n + 1), ∀ k ∈ range (n + 1), ∀ j ∈ range (n + 1 - k),
        ZPoly.wnorm ν' (dsc (g l (k + j)) (avgLevel K H n Fd.W m' (compWPoly (P l) k) j)) ≤
          ENNReal.ofReal (B * Cv) := fun l hl k hk j hj => by
      simp only [mem_range] at hl hk hj
      refine (wnorm_dsc_le (hdeg l (by omega) k j (by omega))
        (fun d hd => hg l (by omega) (k + j) (by omega) d hd) ν').trans ?_
      rw [ENNReal.ofReal_mul hB0]
      exact mul_le_mul' le_rfl (hV l (by omega) k (by omega) j (by omega))
    have hBC : 0 ≤ B * Cv := mul_nonneg hB0 hCv
    have hk : ∀ l ∈ range (n + 1), ∀ k ∈ range (n + 1), ZPoly.wnorm ν' (∑ j ∈ range (n + 1 - k),
        dsc (g l (k + j)) (avgLevel K H n Fd.W m' (compWPoly (P l) k) j)) ≤
          ENNReal.ofReal (((n : ℝ) + 1) * (B * Cv)) := fun l hl k hk => by
      refine (wnorm_sum_le _ _ _).trans ((Finset.sum_le_sum (hterm l hl k hk)).trans ?_)
      rw [Finset.sum_const, card_range]
      exact nsmul_ofReal_le (Nat.sub_le _ _) _
    have hl : ∀ l ∈ range (n + 1), ZPoly.wnorm ν' (∑ k ∈ range (n + 1), ∑ j ∈ range (n + 1 - k),
        dsc (g l (k + j)) (avgLevel K H n Fd.W m' (compWPoly (P l) k) j)) ≤
          ENNReal.ofReal (((n : ℝ) + 1) * (((n : ℝ) + 1) * (B * Cv))) := fun l hl => by
      refine (wnorm_sum_le _ _ _).trans ((Finset.sum_le_sum (hk l hl)).trans ?_)
      rw [Finset.sum_const, card_range]
      exact nsmul_ofReal_le le_rfl _
    refine (wnorm_sum_le _ _ _).trans ((Finset.sum_le_sum hl).trans ?_)
    rw [Finset.sum_const, card_range]
    refine (nsmul_ofReal_le le_rfl _).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    ring

end YMFlow.M2.Proofs.LocalExp
