module

public import YMFlow.M2.Proofs.GaugeStep.Trunc

/-!
# l.gauge for large `β`, with the constants of the used statements as hypotheses

`claim1_large` and `claim2_large` take the bounds of Localisation (Local, Far), of ThirdStep (Lipschitz)
and of hypothesis (ii) as hypotheses with constants, at one level, and bound the two expressions of
l.gauge with `t = β^{-1/2}` and the size `Λ` of the truncated fields.
-/

public section

noncomputable section

open Filter Topology Set
open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.GaugeStep

open YMFlow YMFlow.M2

variable {N : ℕ} {β : ℝ}

/-! ## Row norms of differences -/

theorem cdm_sub_le {k : ℕ} (a b c : (Fin k → Lie N) → ℝ) :
    coordDerivMax (fun Xs => a Xs - c Xs) ≤
      coordDerivMax (fun Xs => a Xs - b Xs) + coordDerivMax (fun Xs => b Xs - c Xs) := by
  unfold coordDerivMax
  refine iSup_le fun as => ?_
  refine le_trans ?_ (add_le_add (le_iSup _ as) (le_iSup _ as))
  rw [← ENNReal.coe_add, ENNReal.coe_le_coe]
  dsimp only
  rw [show a (fun i => lieBasis N (as i)) - c (fun i => lieBasis N (as i)) =
    (a (fun i => lieBasis N (as i)) - b (fun i => lieBasis N (as i))) +
      (b (fun i => lieBasis N (as i)) - c (fun i => lieBasis N (as i))) by ring]
  exact nnnorm_add_le _ _

theorem coefRowNorm_sub_le {l' : ℕ} (d d' d'' : (Fin (l' + 1) → Link ℤ) → (Fin (l' + 1) → Lie N) → ℝ)
    (e : Link ℤ) (D : ℝ) :
    coefRowNorm (fun es Xs => d es Xs - d'' es Xs) e D ≤
      coefRowNorm (fun es Xs => d es Xs - d' es Xs) e D +
        coefRowNorm (fun es Xs => d' es Xs - d'' es Xs) e D := by
  unfold coefRowNorm
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun es => ?_
  rw [← mul_add]
  gcongr
  exact cdm_sub_le _ _ _

theorem coefRowNorm_comm {l' : ℕ} (d d' : (Fin (l' + 1) → Link ℤ) → (Fin (l' + 1) → Lie N) → ℝ)
    (e : Link ℤ) (D : ℝ) :
    coefRowNorm (fun es Xs => d es Xs - d' es Xs) e D =
      coefRowNorm (fun es Xs => d' es Xs - d es Xs) e D := by
  unfold coefRowNorm coordDerivMax
  congr 1
  funext es
  congr 2
  funext as
  dsimp only
  rw [← nnnorm_neg, neg_sub]

theorem fieldSup_le {B : Field ℤ (Lie N)} {K : ℝ} (h : ∀ f, ‖B f‖ ≤ K) :
    fieldSup B Set.univ ≤ ENNReal.ofReal K := by
  unfold fieldSup
  refine iSup₂_le fun f _ => ?_
  rw [← enorm_eq_nnnorm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (h f)

/-! ## The field `Ψ_1` of the truncated fields -/

theorem norm_e3_le {a b c : Lie N} {K : ℝ} (ha : ‖a‖ ≤ K) (hb : ‖b‖ ≤ K) (hc : ‖c‖ ≤ K) :
    ‖((a, b, c) : E3 N)‖ ≤ K := by
  simp only [Prod.norm_def]
  exact max_le ha (max_le hb hc)

section PsiB

variable {c₁ M t Λ : ℝ} {A : Field ℤ (Lie N)} {φ : Pt ℤ → Lie N}
  (htp : 0 < t) (hAΛ : ∀ f, ‖A f‖ ≤ Λ) (hφΛ : ∀ y, ‖φ y‖ ≤ Λ)
include htp hAΛ hφΛ

theorem norm_zs1_le (f : Link ℤ) : ‖zs t 1 A φ f‖ ≤ t * Λ := by
  simp only [zs, one_mul]
  refine norm_e3_le ?_ ?_ ?_ <;> rw [norm_smul, Real.norm_of_nonneg htp.le]
  · exact mul_le_mul_of_nonneg_left (hφΛ _) htp.le
  · exact mul_le_mul_of_nonneg_left (hAΛ _) htp.le
  · exact mul_le_mul_of_nonneg_left (hφΛ _) htp.le

variable (h : SUF N c₁)
  (hM : ∀ z : E3 N, ‖z‖ ≤ c₁ / 6 → ∀ k : ℕ, k ≤ 3 → ‖iteratedFDeriv ℝ k lnk z‖ ≤ M)
  (hsm : t * Λ ≤ c₁ / 12)
include h hM hsm

omit hM in
theorem zs1_small (f : Link ℤ) : ‖zs t 1 A φ f‖ ≤ c₁ / 6 := by
  have := norm_zs1_le htp hAΛ hφΛ f
  have hc := h.log.1
  linarith

/-- `|Ψ_1(A) - A - ∇φ| ≤ MtΛ²`. -/
theorem psi_sub_le (f : Link ℤ) : ‖Psi t 1 A φ f - (A f + grad φ f)‖ ≤ M * t * Λ ^ 2 := by
  have hz := zs1_small htp hAΛ hφΛ h hsm f
  have hT := lnk_taylor_le h hM hz
  have hD : fderiv ℝ lnk 0 (zs t 1 A φ f) = t • (A f + grad φ f) := by
    rw [fderiv_lnk_zero h]
    simp only [zs, one_mul, grad, smul_add, smul_sub]
    abel
  rw [hD] at hT
  have e1 : Psi t 1 A φ f - (A f + grad φ f) = t⁻¹ • (lnk (zs t 1 A φ f) - t • (A f + grad φ f)) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ htp.ne', one_smul]
    rfl
  rw [e1, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 htp.le)]
  have hz1 := norm_zs1_le htp hAΛ hφΛ f
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ hz 0 (by norm_num))
  calc t⁻¹ * ‖lnk (zs t 1 A φ f) - t • (A f + grad φ f)‖ ≤ t⁻¹ * (M * (t * Λ) ^ 2) := by
        gcongr
        exact hT.trans (by gcongr)
    _ = M * t * Λ ^ 2 := by field_simp

theorem norm_psi_le (hsm2 : M * t * (Λ + 1) ≤ 1) (f : Link ℤ) : ‖Psi t 1 A φ f‖ ≤ 4 * Λ := by
  have h1 := psi_sub_le htp hAΛ hφΛ h hM hsm f
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (hφΛ 0)
  have h2 : ‖A f + grad φ f‖ ≤ 3 * Λ := by
    calc ‖A f + grad φ f‖ ≤ ‖A f‖ + (‖φ f.tgt‖ + ‖φ f.1‖) :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
      _ ≤ 3 * Λ := by linarith [hAΛ f, hφΛ f.tgt, hφΛ f.1]
  have h3 : M * t * Λ ^ 2 ≤ Λ := by
    have hMt : 0 ≤ M * t := mul_nonneg ((norm_nonneg _).trans
      (hM _ (zs1_small htp hAΛ hφΛ h hsm f) 0 (by norm_num))) htp.le
    have : M * t * Λ ≤ 1 := le_trans (mul_le_mul_of_nonneg_left (by linarith) hMt) hsm2
    nlinarith
  calc ‖Psi t 1 A φ f‖ = ‖(Psi t 1 A φ f - (A f + grad φ f)) + (A f + grad φ f)‖ := by
        rw [sub_add_cancel]
    _ ≤ M * t * Λ ^ 2 + 3 * Λ := (norm_add_le _ _).trans (add_le_add h1 h2)
    _ ≤ 4 * Λ := by linarith

end PsiB

/-! ## The second claim for large `β` -/

theorem enn_sum_le {a b c d x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hx : 0 ≤ x)
    (hy : 0 ≤ y) :
    ENNReal.ofReal a + (ENNReal.ofReal b * ENNReal.ofReal x + ENNReal.ofReal c) +
        ENNReal.ofReal y * (ENNReal.ofReal d + ENNReal.ofReal d + ENNReal.ofReal d + ENNReal.ofReal d +
          ENNReal.ofReal d) + ENNReal.ofReal a =
      ENNReal.ofReal (a + (b * x + c) + y * (5 * d) + a) := by
  rw [← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_add (by positivity) hc,
      ← ENNReal.ofReal_add hd hd, ← ENNReal.ofReal_add (by positivity) hd,
      ← ENNReal.ofReal_add (by positivity) hd, ← ENNReal.ofReal_add (by positivity) hd,
      ← ENNReal.ofReal_mul hy, ← ENNReal.ofReal_add ha (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) ha]
  congr 1
  ring

section Claim2L

variable {c₁ M t Λ D D' CL CP1 CP2 CN : ℝ} (h : SUF N c₁) (R : WeaklyLocal N β)
  (hM : ∀ z : E3 N, ‖z‖ ≤ c₁ / 6 → ∀ k : ℕ, k ≤ 3 → ‖iteratedFDeriv ℝ k lnk z‖ ≤ M)
  (ht : t = β ^ (-(1 : ℝ) / 2)) (htp : 0 < t) (ht1 : t ≤ 1) (hD : 0 ≤ D) (e : Link ℤ)
  (hFin : ∀ B, FinT R B)
  (hLoc : ∀ B B' : Field ℤ (Lie N), (∀ f ∈ nearLinks β e, B f = B' f) →
    coefRowNorm (l' := 2) (fun es Xs => R.deriv B es Xs - R.deriv B' es Xs) e D ≤ ENNReal.ofReal CL)
  (hNorm : ∀ B : Field ℤ (Lie N), (∀ f, ‖B f‖ ≤ Real.log β ^ D') → ∀ l' : ℕ, l' < 3 →
    wlRowNorm R l' B e D ≤ ENNReal.ofReal CN)
  (hLip : ∀ B B' : Field ℤ (Lie N), (∀ f, ‖B f‖ ≤ Real.log β ^ D') → (∀ f, ‖B' f‖ ≤ Real.log β ^ D') →
    coefRowNorm (l' := 2) (fun es Xs => R.deriv B es Xs - R.deriv B' es Xs) e D ≤
      ENNReal.ofReal CP1 * fieldSup (B - B') Set.univ + ENNReal.ofReal CP2)
  (hCL : 0 ≤ CL) (hCP1 : 0 ≤ CP1) (hCP2 : 0 ≤ CP2) (hCN : 0 ≤ CN)
include h hM ht htp ht1 hD hFin hLoc hNorm hLip hCL hCP1 hCP2 hCN

/-- **The second claim for large `β`**, for fields `A'`, `φ'` which agree with `A`, `φ` on `Y_m(e)`
and are bounded by `Λ`. -/
theorem claim2_large {A A' : Field ℤ (Lie N)} {φ φ' : Pt ℤ → Lie N}
    (hA' : ∀ f ∈ nearLinks β e, A' f = A f) (hφ' : ∀ f ∈ nearLinks β e, grad φ' f = grad φ f)
    (hAΛ : ∀ f, ‖A' f‖ ≤ Λ) (hφΛ : ∀ y, ‖φ' y‖ ≤ Λ) (hsm : t * Λ ≤ c₁ / 12)
    (hsm2 : M * t * (Λ + 1) ≤ 1) (hbig : 4 * Λ ≤ Real.log β ^ D') :
    coefRowNorm (l' := 2) (fun es Xs => R.deriv (A + grad φ) es Xs - R.deriv A es Xs) e D ≤
      ENNReal.ofReal (CL + (CP1 * (M * t * Λ ^ 2) + CP2) +
        8 * (dimL N + 1) ^ 3 * (M * t * (Λ + 1)) * (5 * CN) + CL) := by
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (hφΛ 0)
  have hz := zs1_small htp hAΛ hφΛ h hsm
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ (hz e) 0 (by norm_num))
  have hMt : 0 ≤ M * t := mul_nonneg hM0 htp.le
  set P := Psi t 1 A' φ'
  set B₁ := A' + grad φ'
  have hB₁ : ∀ f, ‖B₁ f‖ ≤ Real.log β ^ D' := fun f => by
    have : ‖B₁ f‖ ≤ 3 * Λ := by
      calc ‖B₁ f‖ ≤ ‖A' f‖ + (‖φ' f.tgt‖ + ‖φ' f.1‖) :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
        _ ≤ 3 * Λ := by linarith [hAΛ f, hφΛ f.tgt, hφΛ f.1]
    linarith
  have hP : ∀ f, ‖P f‖ ≤ Real.log β ^ D' := fun f =>
    (norm_psi_le htp hAΛ hφΛ h hM hsm hsm2 f).trans hbig
  have s1 : coefRowNorm (l' := 2) (fun es Xs => R.deriv (A + grad φ) es Xs - R.deriv B₁ es Xs) e D ≤
      ENNReal.ofReal CL :=
    hLoc _ _ fun f hf => by simp only [B₁, Pi.add_apply, hA' f hf, hφ' f hf]
  have s4 : coefRowNorm (l' := 2) (fun es Xs => R.deriv A' es Xs - R.deriv A es Xs) e D ≤
      ENNReal.ofReal CL :=
    hLoc _ _ fun f hf => hA' f hf
  have s2 : coefRowNorm (l' := 2) (fun es Xs => R.deriv B₁ es Xs - R.deriv P es Xs) e D ≤
      ENNReal.ofReal CP1 * ENNReal.ofReal (M * t * Λ ^ 2) + ENNReal.ofReal CP2 := by
    refine (hLip B₁ P hB₁ hP).trans ?_
    gcongr
    refine fieldSup_le fun f => ?_
    rw [Pi.sub_apply, norm_sub_rev]
    exact psi_sub_le htp hAΛ hφΛ h hM hsm f
  have hzt : ∀ f, ‖zs t 1 A' φ' f‖ ≤ t * (Λ + 1) := fun f =>
    (norm_zs1_le htp hAΛ hφΛ f).trans (by nlinarith)
  have s3 : coefRowNorm (l' := 2) (fun es Xs => R.deriv P es Xs - R.deriv A' es Xs) e D ≤
      ENNReal.ofReal (8 * (dimL N + 1) ^ 3 * (M * t * (Λ + 1))) *
        (ENNReal.ofReal CN + ENNReal.ofReal CN + ENNReal.ofReal CN + ENNReal.ofReal CN +
          ENNReal.ofReal CN) := by
    rw [coefRowNorm_comm]
    refine (row_diff_le h R ht htp hz (hFin A') (hFin P) (by positivity) hsm2 ?_ ?_ ?_ e hD).trans ?_
    · intro f X
      refine (K1_sub_le hM htp hz h f X).trans ?_
      calc M * ‖zs t 1 A' φ' f‖ * ‖X‖ ≤ M * (t * (Λ + 1)) * ‖X‖ := by gcongr; exact hzt f
        _ = _ := by ring
    · intro f X Y
      refine (K2_le hM htp hz f X Y).trans ?_
      have : t * M ≤ M * t * (Λ + 1) := by nlinarith
      gcongr
    · intro f X Y Z
      refine (K3_le hM htp hz f X Y Z).trans ?_
      have : t ^ 2 * M ≤ M * t * (Λ + 1) := by nlinarith [mul_nonneg hMt htp.le]
      gcongr
    · have hP' := hNorm P hP
      gcongr
      exacts [hP' 2 (by norm_num), hP' 1 (by norm_num), hP' 1 (by norm_num), hP' 1 (by norm_num),
        hP' 0 (by norm_num)]
  rw [← enn_sum_le hCL hCP1 hCP2 hCN (by positivity) (by positivity)]
  calc _ ≤ coefRowNorm (l' := 2) (fun es Xs => R.deriv (A + grad φ) es Xs - R.deriv B₁ es Xs) e D +
        (coefRowNorm (l' := 2) (fun es Xs => R.deriv B₁ es Xs - R.deriv P es Xs) e D +
          (coefRowNorm (l' := 2) (fun es Xs => R.deriv P es Xs - R.deriv A' es Xs) e D +
            coefRowNorm (l' := 2) (fun es Xs => R.deriv A' es Xs - R.deriv A es Xs) e D)) := by
        refine (coefRowNorm_sub_le (l' := 2) _ (fun es Xs => R.deriv B₁ es Xs) _ e D).trans
          (add_le_add le_rfl ?_)
        refine (coefRowNorm_sub_le (l' := 2) _ (fun es Xs => R.deriv P es Xs) _ e D).trans
          (add_le_add le_rfl ?_)
        exact coefRowNorm_sub_le (l' := 2) _ (fun es Xs => R.deriv A' es Xs) _ e D
    _ ≤ ENNReal.ofReal CL + ((ENNReal.ofReal CP1 * ENNReal.ofReal (M * t * Λ ^ 2) + ENNReal.ofReal CP2) +
          (ENNReal.ofReal (8 * (dimL N + 1) ^ 3 * (M * t * (Λ + 1))) *
            (ENNReal.ofReal CN + ENNReal.ofReal CN + ENNReal.ofReal CN + ENNReal.ofReal CN +
              ENNReal.ofReal CN) + ENNReal.ofReal CL)) := by
        gcongr
    _ = _ := by ring

end Claim2L

/-! ## The first claim for large `β` -/

section Claim1L

variable {c₁ M t Λ D D' CL CF CN K₀ : ℝ} (h : SUF N c₁) (R : WeaklyLocal N β)
  (hM : ∀ z : E3 N, ‖z‖ ≤ c₁ / 6 → ∀ k : ℕ, k ≤ 3 → ‖iteratedFDeriv ℝ k lnk z‖ ≤ M)
  (ht : t = β ^ (-(1 : ℝ) / 2)) (htp : 0 < t) (ht1 : t ≤ 1) (hD : 0 ≤ D) (e : Link ℤ)
  (hFin : ∀ B, FinT R B)
  (hLoc : ∀ B B' : Field ℤ (Lie N), (∀ f ∈ nearLinks β e, B f = B' f) →
    coefRowNorm (l' := 2) (fun es Xs => R.deriv B es Xs - R.deriv B' es Xs) e (D + D) ≤
      ENNReal.ofReal CL)
  (hFar : ∀ B : Field ℤ (Lie N), termRowSum R (farTerms β e) 2 B e (D + D) ≤ ENNReal.ofReal CF)
  (hNorm : ∀ B : Field ℤ (Lie N), (∀ f, ‖B f‖ ≤ Real.log β ^ D') → ∀ l' : ℕ, l' < 3 →
    wlRowNorm R l' B e D ≤ ENNReal.ofReal CN)
  (hBnd : ∀ (B : Field ℤ (Lie N)) (l' : ℕ), l' < 3 →
    termRowSum R Set.univ l' B e D ≠ ⊤ ∧ wlRowNorm R l' B e D ≠ ⊤)
  (hCL : 0 ≤ CL) (hCF : 0 ≤ CF) (hCN : 0 ≤ CN) (hK₀ : 0 ≤ K₀)
include h hM ht htp ht1 hD hFin hLoc hFar hNorm hBnd hCL hCF hCN hK₀

/-- **The first claim for large `β`**, for fields `A'`, `φ'` which agree with `A`, `φ` on `Y_m(e)`
(`∇φ'` agrees with `∇φ`) and are bounded by `Λ`. -/
theorem claim1_large {A A' A₂ : Field ℤ (Lie N)} {φ φ' : Pt ℤ → Lie N} {X : Lie N} (hX : ‖X‖ ≤ 1)
    (hA' : ∀ f ∈ nearLinks β e, A' f = A f) (hφ' : ∀ f ∈ nearLinks β e, grad φ' f = grad φ f)
    (hφ : ∀ y, ‖φ y‖ ≤ K₀ * (1 + (pdist e.1 y : ℝ)) ^ D)
    (hφφ : ∀ y, ‖φ y - φ' y‖ ≤ K₀ * (1 + (pdist e.1 y : ℝ)) ^ D)
    (hY : ∀ f, ‖A₂ f‖ ≤ K₀ * (1 + (ldist e f : ℝ)) ^ D)
    (hAΛ : ∀ f, ‖A' f‖ ≤ Λ) (hφΛ : ∀ y, ‖φ' y‖ ≤ Λ) (hsm : t * Λ ≤ c₁ / 12)
    (hbig : Λ ≤ Real.log β ^ D') :
    Summable (fun p : Link ℤ × Link ℤ => R.deriv A ![e, p.1, p.2] ![X, A₂ p.1, grad φ p.2]) ∧
      |∑' p : Link ℤ × Link ℤ, R.deriv A ![e, p.1, p.2] ![X, A₂ p.1, grad φ p.2]| ≤
        dimL N ^ 3 * (K₀ * (2 * 2 ^ D * K₀)) * CL + K₀ * (2 * 2 ^ D * K₀) * CF +
          3 * ((dimL N + 1) ^ 3 * (t * (M + 1) ^ 2 * (Λ + 1) ^ 2) * K₀) * (CN + CN + CN) := by
  have hc1 := h.log.1
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (hφΛ 0)
  have hd : (0 : ℝ) ≤ dimL N := Nat.cast_nonneg _
  have hKZ : 0 ≤ 2 * 2 ^ D * K₀ := by positivity
  have hx0 := norm_nonneg X
  have d₁ := (hFin A).isCml h.log h.pos R (l' := 2) (by norm_num)
  have d₂ := (hFin A').isCml h.log h.pos R (l' := 2) (by norm_num)
  have hZ := norm_grad_le hK₀ hD hφ
  have hZZ : ∀ f, ‖(grad φ - grad φ') f‖ ≤ (2 * 2 ^ D * K₀) * (1 + (ldist e f : ℝ)) ^ D := by
    rw [← grad_sub]
    exact norm_grad_le hK₀ hD fun y => by simpa only [Pi.sub_apply] using hφφ y
  have hZ0 : ∀ f ∈ nearLinks β e, (grad φ - grad φ') f = 0 := fun f hf => by
    rw [Pi.sub_apply, hφ' f hf, sub_self]
  -- the three pieces
  have hL := hLoc A A' fun f hf => (hA' f hf).symm
  have T1 := pair3 (d₁.sub d₂) e X A₂ (grad φ) hK₀ hKZ hD hD hY hZ
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hL)
  have T2 := pair_far h.log h.pos R A' e X A₂ (grad φ - grad φ') hK₀ hKZ hD hD hY hZZ hZ0
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hFar A'))
  have hz : ∀ f, ‖zs t 0 A' φ' f‖ ≤ c₁ / 6 := fun f => by
    have := norm_zs0_le htp.le A' φ' f
    have := mul_le_mul_of_nonneg_left (hAΛ f) htp.le
    linarith
  have hA1 : ∀ f, t * ‖A' f‖ < c₁ / 3 := fun f => by
    have := mul_le_mul_of_nonneg_left (hAΛ f) htp.le
    linarith
  have T3 := claim1_core h R hM ht htp hz hA1 hφΛ hAΛ (hFin A') e X A₂ hK₀ hD hY
    (fun l' hl => (hBnd A' l' hl).1) (fun l' hl => (hBnd A' l' hl).2) ht1 hX
  obtain ⟨hs, hle⟩ := split3 (d₁ := fun es Xs => R.deriv A es Xs) d₂ e X A₂ (grad φ) (grad φ')
    T1.1 T2.1 T3.1
  refine ⟨hs, hle.trans ?_⟩
  have hN' : ∀ l' : ℕ, l' < 3 → (wlRowNorm R l' A' e D).toReal ≤ CN := fun l' hl =>
    ENNReal.toReal_le_of_le_ofReal hCN (hNorm A' (fun f => (hAΛ f).trans hbig) l' hl)
  refine add_le_add (add_le_add ?_ ?_) ?_
  · refine T1.2.trans ?_
    have := ENNReal.toReal_le_of_le_ofReal hCL hL
    have h1 : ‖X‖ * K₀ * (2 * 2 ^ D * K₀) ≤ K₀ * (2 * 2 ^ D * K₀) := by
      have : 0 ≤ K₀ * (2 * 2 ^ D * K₀) := by positivity
      nlinarith
    calc dimL N ^ 3 * (‖X‖ * K₀ * (2 * 2 ^ D * K₀)) *
          (coefRowNorm (l' := 2) (fun es Xs => R.deriv A es Xs - R.deriv A' es Xs) e (D + D)).toReal
        ≤ dimL N ^ 3 * (K₀ * (2 * 2 ^ D * K₀)) * CL := by gcongr
      _ = _ := rfl
  · refine T2.2.trans ?_
    have := ENNReal.toReal_le_of_le_ofReal hCF (hFar A')
    have h1 : ‖X‖ * K₀ * (2 * 2 ^ D * K₀) ≤ K₀ * (2 * 2 ^ D * K₀) := by
      have : 0 ≤ K₀ * (2 * 2 ^ D * K₀) := by positivity
      nlinarith
    gcongr
  · refine T3.2.trans ?_
    have := hN' 2 (by norm_num)
    have := hN' 1 (by norm_num)
    have := hN' 0 (by norm_num)
    gcongr

end Claim1L

end YMFlow.M2.Proofs.GaugeStep
