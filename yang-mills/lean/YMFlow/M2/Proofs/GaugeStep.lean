module

public import YMFlow.M2.Proofs.GaugeStep.Large
public import YMFlow.M2.Proofs.GaugeStep.Asym
public import YMFlow.M1.Statements.Facts
import YMFlow.Lib.Gaussian.Gaussian05
import YMFlow.Lib.Misc.Misc05
import YMFlow.Lib.Misc.Misc12

/-!
# l.gauge (Lemma 10.6, 10:191-241)

For large `β = β_m` the fields are truncated outside `Y_m(e)` (Step 1, `Trunc`), and the two claims are
`claim1_large` (Step 3) and `claim2_large` (Step 4), with the constants of Localisation (Local, Far),
ThirdStep (Lipschitz) and hypothesis (ii) of t.contraction. For `β` below a threshold `β₀` (chosen
before the data, `exists_large`) both expressions are bounded by Localisation.Bound.
-/

public section

noncomputable section

open Filter Topology Set
open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.GaugeStep

open YMFlow YMFlow.M2

variable {N : ℕ} {β : ℝ}

/-! ## Small `β` -/

theorem cdm_sub_le' {k : ℕ} (a c : (Fin k → Lie N) → ℝ) :
    coordDerivMax (fun Xs => a Xs - c Xs) ≤ coordDerivMax a + coordDerivMax c := by
  unfold coordDerivMax
  refine iSup_le fun as => ?_
  refine le_trans ?_ (add_le_add (le_iSup _ as) (le_iSup _ as))
  rw [← ENNReal.coe_add, ENNReal.coe_le_coe]
  exact nnnorm_sub_le _ _

theorem claim2_small (R : WeaklyLocal N β) (A B : Field ℤ (Lie N)) (e : Link ℤ) (D : ℝ) :
    coefRowNorm (l' := 2) (fun es Xs => R.deriv B es Xs - R.deriv A es Xs) e D ≤
      wlRowNorm R 2 B e D + wlRowNorm R 2 A e D := by
  unfold wlRowNorm coefRowNorm
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun es => ?_
  rw [← mul_add]
  gcongr
  exact cdm_sub_le' _ _

theorem claim1_small {c₁ : ℝ} (h : SUF N c₁) (R : WeaklyLocal N β) {A A₂ : Field ℤ (Lie N)}
    (hA : FinT R A) {φ : Pt ℤ → Lie N} {X : Lie N} {e : Link ℤ} {D K₀ CB : ℝ} (hD : 0 ≤ D)
    (hK₀ : 0 ≤ K₀) (hX : ‖X‖ ≤ 1) (hφ : ∀ y, ‖φ y‖ ≤ K₀ * (1 + (pdist e.1 y : ℝ)) ^ D)
    (hY : ∀ f, ‖A₂ f‖ ≤ K₀ * (1 + (ldist e f : ℝ)) ^ D)
    (hrow : wlRowNorm R 2 A e (D + D) ≤ ENNReal.ofReal CB) (hCB : 0 ≤ CB) :
    Summable (fun p : Link ℤ × Link ℤ => R.deriv A ![e, p.1, p.2] ![X, A₂ p.1, grad φ p.2]) ∧
      |∑' p : Link ℤ × Link ℤ, R.deriv A ![e, p.1, p.2] ![X, A₂ p.1, grad φ p.2]| ≤
        dimL N ^ 3 * (K₀ * (2 * 2 ^ D * K₀)) * CB := by
  have d₁ := hA.isCml h.log h.pos R (l' := 2) (by norm_num)
  have hKZ : 0 ≤ 2 * 2 ^ D * K₀ := by positivity
  have T := pair3 d₁ e X A₂ (grad φ) hK₀ hKZ hD hD hY (norm_grad_le hK₀ hD hφ)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hrow)
  refine ⟨T.1, T.2.trans ?_⟩
  have h1 := ENNReal.toReal_le_of_le_ofReal hCB hrow
  have h2 : ‖X‖ * K₀ * (2 * 2 ^ D * K₀) ≤ K₀ * (2 * 2 ^ D * K₀) := by
    have : 0 ≤ K₀ * (2 * 2 ^ D * K₀) := by positivity
    nlinarith [norm_nonneg X]
  have hd : (0 : ℝ) ≤ dimL N := Nat.cast_nonneg _
  have h0 : 0 ≤ (wlRowNorm R 2 A e (D + D)).toReal := ENNReal.toReal_nonneg
  calc dimL N ^ 3 * (‖X‖ * K₀ * (2 * 2 ^ D * K₀)) * (wlRowNorm R 2 A e (D + D)).toReal
      ≤ dimL N ^ 3 * (K₀ * (2 * 2 ^ D * K₀)) * (wlRowNorm R 2 A e (D + D)).toReal := by gcongr
    _ ≤ _ := by gcongr

/-! ## The used statements at one level -/

theorem finT_of_bound (R : WeaklyLocal N β) {D C : ℝ} (hD : 0 ≤ D)
    (h : ∀ l' : ℕ, l' < 3 → ∀ (A : Field ℤ (Lie N)) (e : Link ℤ),
      termRowSum R Set.univ l' A e D ≤ ENNReal.ofReal C) (B : Field ℤ (Lie N)) : FinT R B :=
  fun l' hl es => ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((tsum_dirDerivSup_le R l' B es hD).trans (h l' hl B (es 0)))

theorem wl_le_normD (R : WeaklyLocal N β) {l' : ℕ} (hl : l' < 3) {D : ℝ} {B : Field ℤ (Lie N)}
    (hB : ∀ f, ‖B f‖ ≤ Real.log β ^ D) (e : Link ℤ) : wlRowNorm R l' B e D ≤ R.normD D := by
  unfold WeaklyLocal.normD normDOf wlRowNorm coefRowNorm
  exact le_iSup₂_of_le l' (Finset.mem_range.2 hl) (le_iSup₂_of_le B hB (le_iSup_of_le e le_rfl))

/-- **Large `β`**: the two claims with the constants of the used statements at the level. -/
theorem large_case {c₁ M u ε₁ D δ CLo CFo CN CPo : ℝ} (h : SUF N c₁)
    (hM : ∀ z : E3 N, ‖z‖ ≤ c₁ / 6 → ∀ k : ℕ, k ≤ 3 → ‖iteratedFDeriv ℝ k lnk z‖ ≤ M) (hM0 : 0 ≤ M)
    (R : WeaklyLocal N β) (hβ1 : 1 ≤ β) (hD0 : 0 ≤ D) (hε₁ : 0 < ε₁)
    (hCLo : 0 ≤ CLo) (hCFo : 0 ≤ CFo) (hCN : 0 ≤ CN) (hCPo : 0 ≤ CPo)
    (hδ1 : δ ≤ c₁ / 12) (hδ2 : δ ≤ 1 / (M + 1))
    (hL4 : 4 ≤ Real.log β) (hP1 : 4 * Real.log β ^ (13 * D) ≤ β ^ (ε₁ / 2))
    (hP2 : 4 * Real.log β ^ (13 * D) ≤ δ * β ^ ((1 : ℝ) / 2)) (e : Link ℤ) (hFin : ∀ B, FinT R B)
    (hLocR : ∀ B B' : Field ℤ (Lie N), (∀ f ∈ nearLinks β e, B f = B' f) →
        coefRowNorm (l' := 2) (fun es Xs => R.deriv B es Xs - R.deriv B' es Xs) e (D + D) ≤
          ENNReal.ofReal (CLo * β ^ (-(u + 1 / 2))))
    (hFarR : ∀ B : Field ℤ (Lie N), termRowSum R (farTerms β e) 2 B e (D + D) ≤
        ENNReal.ofReal (CFo * β ^ (-(u + 1 / 2))))
    (hNormR : ∀ B : Field ℤ (Lie N), (∀ f, ‖B f‖ ≤ Real.log β ^ (6 * D + 1)) → ∀ l' : ℕ, l' < 3 →
        wlRowNorm R l' B e D ≤ ENNReal.ofReal (CN * β ^ (-u + ε₁ / 2)))
    (hLipR : ∀ B B' : Field ℤ (Lie N), (∀ f, ‖B f‖ ≤ Real.log β ^ (6 * D + 1)) →
        (∀ f, ‖B' f‖ ≤ Real.log β ^ (6 * D + 1)) →
        coefRowNorm (l' := 2) (fun es Xs => R.deriv B es Xs - R.deriv B' es Xs) e D ≤
          ENNReal.ofReal (CPo * β ^ (-u + ε₁ / 2)) * fieldSup (B - B') Set.univ +
            ENNReal.ofReal (CPo * β ^ (-(u + 1 / 2) + ε₁ / 2)))
    (hBnd : ∀ (B : Field ℤ (Lie N)) (l' : ℕ), l' < 3 →
        termRowSum R Set.univ l' B e D ≠ ⊤ ∧ wlRowNorm R l' B e D ≠ ⊤)
    {A A₂ : Field ℤ (Lie N)} {φ : Pt ℤ → Lie N} {X₁ : Lie N} (hX : ‖X₁‖ ≤ 1)
    (hAf : ∀ f, ‖A f‖ ≤ Real.log β ^ D * (1 + (ldist e f : ℝ)) ^ D)
    (hA₂f : ∀ f, ‖A₂ f‖ ≤ Real.log β ^ D * (1 + (ldist e f : ℝ)) ^ D)
    (hφ : ∀ y, ‖φ y‖ ≤ Real.log β ^ D * (1 + (pdist e.1 y : ℝ)) ^ D) :
    (Summable (fun p : Link ℤ × Link ℤ => R.deriv A ![e, p.1, p.2] ![X₁, A₂ p.1, grad φ p.2]) ∧
      |∑' p : Link ℤ × Link ℤ, R.deriv A ![e, p.1, p.2] ![X₁, A₂ p.1, grad φ p.2]| ≤
        (2 * 2 ^ D * (dimL N ^ 3 * CLo + CFo) + 9 * (dimL N + 1) ^ 3 * (M + 1) ^ 2 * CN) *
          β ^ (-(u + 1 / 2) + ε₁)) ∧
    coefRowNorm (l' := 2) (fun es Xs => R.deriv (A + grad φ) es Xs - R.deriv A es Xs) e D ≤
      ENNReal.ofReal ((2 * CLo + CPo * M + CPo + 40 * (dimL N + 1) ^ 3 * M * CN) *
        β ^ (-(u + 1 / 2) + ε₁)) := by
  have hβ0 : 0 < β := by linarith
  have hd : (0 : ℝ) ≤ dimL N := Nat.cast_nonneg _
  set L := Real.log β with hLdef
  set K₀ := L ^ D with hK₀def
  have hK₀ : 0 ≤ K₀ := Real.rpow_nonneg (by linarith) _
  set Xb := β ^ (-(u + 1 / 2) + ε₁) with hXbdef
  have hX0 : 0 ≤ Xb := Real.rpow_nonneg hβ0.le _
  set Λ := L ^ D * (2 + L ^ 4) ^ D with hΛdef
  set t := β ^ (-(1 : ℝ) / 2) with htdef
  have htp : 0 < t := Real.rpow_pos_of_pos hβ0 _
  have ht1 : t ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hβ1 (by norm_num)
  have hLD1 : 1 ≤ K₀ := one_le_Lrpow hL4 hD0
  have hK₀Λ : K₀ ≤ Λ := lam_ge hL4 hD0
  have hΛ0 : 0 ≤ Λ := hK₀.trans hK₀Λ
  set P := (Λ + 1) ^ 2 * K₀ with hPdef
  have hPpoly : P ≤ 4 * L ^ (13 * D) := lam_poly_le hL4 hD0
  have hPδ : P ≤ δ * β ^ ((1 : ℝ) / 2) := hPpoly.trans hP2
  have htβ : t * β ^ ((1 : ℝ) / 2) = 1 := by
    rw [htdef, ← Real.rpow_add hβ0]; norm_num
  have htP : t * P ≤ δ := by
    calc t * P ≤ t * (δ * β ^ ((1 : ℝ) / 2)) := mul_le_mul_of_nonneg_left hPδ htp.le
      _ = δ := by rw [mul_left_comm, htβ, mul_one]
  have hΛP : Λ + 1 ≤ P := by
    calc Λ + 1 ≤ (Λ + 1) ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
      _ ≤ (Λ + 1) ^ 2 * K₀ := le_mul_of_one_le_right (by positivity) hLD1
  have hΛ2P : Λ ^ 2 ≤ P := by
    calc Λ ^ 2 ≤ (Λ + 1) ^ 2 := by gcongr; linarith
      _ ≤ (Λ + 1) ^ 2 * K₀ := le_mul_of_one_le_right (by positivity) hLD1
  have hsm : t * Λ ≤ c₁ / 12 := by
    have : t * Λ ≤ t * P := mul_le_mul_of_nonneg_left (by linarith) htp.le
    linarith
  have hsm2 : M * t * (Λ + 1) ≤ 1 := by
    have h1 : t * (Λ + 1) ≤ δ := (mul_le_mul_of_nonneg_left hΛP htp.le).trans htP
    have h2 : δ ≤ 1 / (M + 1) := hδ2
    have h3 : M * (1 / (M + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by linarith)]; linarith
    calc M * t * (Λ + 1) = M * (t * (Λ + 1)) := by ring
      _ ≤ M * (1 / (M + 1)) := mul_le_mul_of_nonneg_left (h1.trans h2) hM0
      _ ≤ 1 := h3
  have hbig : 4 * Λ ≤ L ^ (6 * D + 1) := four_lam_le hL4 hD0
  have hbig1 : Λ ≤ L ^ (6 * D + 1) := by linarith
  have hLocR1 : ∀ B B' : Field ℤ (Lie N), (∀ f ∈ nearLinks β e, B f = B' f) →
      coefRowNorm (l' := 2) (fun es Xs => R.deriv B es Xs - R.deriv B' es Xs) e D ≤
        ENNReal.ofReal (CLo * β ^ (-(u + 1 / 2))) := fun B B' hBB =>
    (Lib.Misc.coefRowNorm_mono _ e (by linarith)).trans (hLocR B B' hBB)
  have hAΛ : ∀ f, ‖cutA β e A f‖ ≤ Λ := norm_cutA_le hK₀ hD0 hAf
  have hφΛ : ∀ y, ‖cutP β e φ y‖ ≤ Λ := norm_cutP_le hK₀ hD0 hφ
  have hφφ : ∀ y, ‖φ y - cutP β e φ y‖ ≤ K₀ * (1 + (pdist e.1 y : ℝ)) ^ D := fun y =>
    (norm_sub_cutP_le y).trans (hφ y)
  have hb1 : β ^ (-(u + 1 / 2)) ≤ Xb := Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith)
  have hb2 : β ^ (-(u + 1 / 2) + ε₁ / 2) ≤ Xb :=
    Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith)
  have hb3 : t * β ^ (ε₁ / 2) * β ^ (-u + ε₁ / 2) = Xb := by
    rw [htdef, hXbdef, ← Real.rpow_add hβ0, ← Real.rpow_add hβ0]; congr 1; ring
  have hbP : t * P * β ^ (-u + ε₁ / 2) ≤ Xb := by
    rw [← hb3]
    have := Real.rpow_nonneg hβ0.le (-u + ε₁ / 2)
    gcongr
    exact hPpoly.trans hP1
  have hKK : K₀ * K₀ * β ^ (-(u + 1 / 2)) ≤ Xb := by
    have h1 : K₀ * K₀ ≤ β ^ (ε₁ / 2) := by
      have : K₀ * K₀ ≤ Λ ^ 2 := by rw [sq]; exact mul_le_mul hK₀Λ hK₀Λ hK₀ hΛ0
      linarith [hPpoly.trans hP1]
    have := Real.rpow_nonneg hβ0.le (-(u + 1 / 2))
    calc K₀ * K₀ * β ^ (-(u + 1 / 2)) ≤ β ^ (ε₁ / 2) * β ^ (-(u + 1 / 2)) := by gcongr
      _ = β ^ (-(u + 1 / 2) + ε₁ / 2) := by rw [← Real.rpow_add hβ0]; ring_nf
      _ ≤ Xb := hb2
  have hpb := Real.rpow_nonneg hβ0.le (-u + ε₁ / 2)
  refine ⟨?_, ?_⟩
  · obtain ⟨hs, hle⟩ := claim1_large h R hM htdef htp ht1 hD0 e hFin hLocR hFarR hNormR hBnd
      (by positivity) (by positivity) (by positivity) hK₀ hX (fun f hf => cutA_near A hf) (fun f hf => grad_cutP_near φ hf)
      hφ hφφ hA₂f hAΛ hφΛ hsm hbig1
    exact ⟨hs, hle.trans ((large_real1 hd hCLo hCFo hCN hKK hbP).trans
      le_rfl)⟩
  · refine (claim2_large h R hM htdef htp ht1 hD0 e hFin hLocR1 hNormR hLipR (by positivity)
      (by positivity) (by positivity) (by positivity) (fun f hf => cutA_near A hf) (fun f hf => grad_cutP_near φ hf) hAΛ hφΛ
      hsm hsm2 hbig).trans (ENNReal.ofReal_le_ofReal ?_)
    refine large_real2 hd hCLo hCPo hCN hM0 hb1 hb2 ?_ ?_
    · exact le_trans (by gcongr) hbP
    · exact le_trans (by gcongr) hbP

/-! ## The proof -/

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.M2.Localisation.Stmt N ε K) → (_root_.YMFlow.M2.ThirdStep.Stmt N ε K) →
      (_root_.YMFlow.M2.Orbit.Stmt N) → (_root_.YMFlow.Facts.SU.Stmt N) →
        _root_.YMFlow.M2.GaugeStep.Stmt N ε K := by
  intro N ε K hLoc hThird _ hSU u cdec Cdec C2 C3 D hD ε₁ hε₁
  obtain ⟨hBound, hFarS, hLocal, -⟩ := hLoc
  obtain ⟨-, -, hLip⟩ := hThird
  obtain ⟨hmul, -, hinv, hexp, -, ⟨c₁, hc₁⟩, -⟩ := hSU K.two_le_N
  have h : SUF N c₁ := ⟨hc₁, by have := K.two_le_N; omega, hmul, hinv, hexp⟩
  obtain ⟨M, hM0, hM⟩ := lnk_bound h
  have hc1 : 0 < c₁ := hc₁.1
  by_cases hu : 0 ≤ u
  swap
  · exact ⟨0, fun Dt => absurd Dt.hyp.u_nonneg hu⟩
  have hD0 : 0 ≤ D := by linarith
  have hw0 : 0 ≤ u + 1 / 2 := by linarith
  obtain ⟨CB1, hCB1⟩ := hBound u cdec Cdec C2 C3 D hD
  obtain ⟨CB2, hCB2⟩ := hBound u cdec Cdec C2 C3 (D + D) (by linarith)
  obtain ⟨CF, hCF⟩ := hFarS u cdec Cdec C2 C3 (D + D) (by linarith) (u + 1 / 2) hw0
  obtain ⟨CL, hCL⟩ := hLocal u cdec Cdec C2 C3 (D + D) (by linarith) (u + 1 / 2) hw0
  obtain ⟨CP, hCP⟩ := hLip u cdec Cdec C2 C3 (6 * D + 1) (by linarith) (ε₁ / 2) (by linarith)
  have hδ : 0 < min (c₁ / 12) (1 / (M + 1)) := lt_min (by positivity) (by positivity)
  obtain ⟨β₀, hβ₀3, hβ₀⟩ := exists_large D hε₁ hδ
  set δ := min (c₁ / 12) (1 / (M + 1)) with hδdef
  set CN := max (C2 (6 * D + 1) (ε₁ / 2)) 0 with hCNdef
  set CLo := max CL 0 with hCLodef
  set CFo := max CF 0 with hCFodef
  set CPo := max CP 0 with hCPodef
  set Q := Real.log β₀ ^ D with hQdef
  have hd : (0 : ℝ) ≤ dimL N := Nat.cast_nonneg _
  have hCN : 0 ≤ CN := le_max_right _ _
  have hCLo : 0 ≤ CLo := le_max_right _ _
  have hCFo : 0 ≤ CFo := le_max_right _ _
  have hCPo : 0 ≤ CPo := le_max_right _ _
  have hQ : 0 ≤ Q := Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  set C1L := 2 * 2 ^ D * (dimL N ^ 3 * CLo + CFo) + 9 * (dimL N + 1) ^ 3 * (M + 1) ^ 2 * CN with hC1L
  set C2L := 2 * CLo + CPo * M + CPo + 40 * (dimL N + 1) ^ 3 * M * CN with hC2L
  set Cs1 := dimL N ^ 3 * (Q * (2 * 2 ^ D * Q)) * (|CB2| * β₀ ^ |CB2|) * β₀ ^ (u + 1 / 2) with hCs1
  set Cs2 := 2 * (|CB1| * β₀ ^ |CB1|) * β₀ ^ (u + 1 / 2) with hCs2
  have hC1L0 : 0 ≤ C1L := by positivity
  have hC2L0 : 0 ≤ C2L := by positivity
  have hCs10 : 0 ≤ Cs1 := by positivity
  have hCs20 : 0 ≤ Cs2 := by positivity
  refine ⟨C1L + C2L + Cs1 + Cs2, fun Dt m hm e φ hφ A A₂ hA hA₂ X₁ hX => ?_⟩
  have hβ3 : 3 ≤ Dt.βs m := Dt.hyp.three_le m hm
  set β := Dt.βs m with hβdef
  set R := Dt.R m with hRdef
  have hβ1 : 1 ≤ β := by linarith
  have hβ0 : 0 < β := by linarith
  set L := Real.log β with hLdef
  have hL1 : 1 ≤ L := Lib.Gaussian.one_le_log hβ3
  set K₀ := L ^ D with hK₀def
  have hK₀ : 0 ≤ K₀ := Real.rpow_nonneg (by linarith) _
  have hAf := Lib.Misc.norm_le_of_weightedSup hK₀ hA
  have hA₂f := Lib.Misc.norm_le_of_weightedSup hK₀ hA₂
  have hFin : ∀ B, FinT R B := finT_of_bound R hD0 fun l' hl B f => (hCB1 Dt m hm l' hl B f).2
  set Xb := β ^ (-(u + 1 / 2) + ε₁) with hXbdef
  have hX0 : 0 ≤ Xb := Real.rpow_nonneg hβ0.le _
  suffices H : (Summable (fun p : Link ℤ × Link ℤ =>
        R.deriv A ![e, p.1, p.2] ![X₁, A₂ p.1, grad φ p.2]) ∧
        |∑' p : Link ℤ × Link ℤ, R.deriv A ![e, p.1, p.2] ![X₁, A₂ p.1, grad φ p.2]| ≤
          (C1L + Cs1) * Xb) ∧
      coefRowNorm (l' := 2) (fun es Xs => R.deriv (A + grad φ) es Xs - R.deriv A es Xs) e D ≤
        ENNReal.ofReal ((C2L + Cs2) * Xb) by
    refine ⟨⟨H.1.1, H.1.2.trans (mul_le_mul_of_nonneg_right (by linarith) hX0)⟩,
      H.2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) hX0))⟩
  by_cases hlarge : β₀ ≤ β
  · obtain ⟨hL4, hP1, hP2⟩ := hβ₀ β hlarge
    have hLocR : ∀ B B' : Field ℤ (Lie N), (∀ f ∈ nearLinks β e, B f = B' f) →
        coefRowNorm (l' := 2) (fun es Xs => R.deriv B es Xs - R.deriv B' es Xs) e (D + D) ≤
          ENNReal.ofReal (CLo * β ^ (-(u + 1 / 2))) := fun B B' hBB =>
      (hCL Dt m hm 2 (by norm_num) B B' e hBB).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hβ0.le _)))
    have hFarR : ∀ B : Field ℤ (Lie N), termRowSum R (farTerms β e) 2 B e (D + D) ≤
        ENNReal.ofReal (CFo * β ^ (-(u + 1 / 2))) := fun B =>
      (hCF Dt m hm 2 (by norm_num) B e).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hβ0.le _)))
    have hNormR : ∀ B : Field ℤ (Lie N), (∀ f, ‖B f‖ ≤ L ^ (6 * D + 1)) → ∀ l' : ℕ, l' < 3 →
        wlRowNorm R l' B e D ≤ ENNReal.ofReal (CN * β ^ (-u + ε₁ / 2)) := fun B hB l' hl =>
      (Lib.Misc.coefRowNorm_mono _ e (by linarith)).trans ((wl_le_normD R hl hB e).trans
        ((Dt.hyp.norm (6 * D + 1) (by linarith) (ε₁ / 2) (by linarith) m hm).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (Real.rpow_nonneg hβ0.le _)))))
    have hLipR : ∀ B B' : Field ℤ (Lie N), (∀ f, ‖B f‖ ≤ L ^ (6 * D + 1)) →
        (∀ f, ‖B' f‖ ≤ L ^ (6 * D + 1)) →
        coefRowNorm (l' := 2) (fun es Xs => R.deriv B es Xs - R.deriv B' es Xs) e D ≤
          ENNReal.ofReal (CPo * β ^ (-u + ε₁ / 2)) * fieldSup (B - B') Set.univ +
            ENNReal.ofReal (CPo * β ^ (-(u + 1 / 2) + ε₁ / 2)) := fun B B' hB hB' => by
      refine (Lib.Misc.coefRowNorm_mono _ e (by linarith)).trans ((hCP Dt m hm e B B' hB hB').trans ?_)
      have hp1 := Real.rpow_nonneg hβ0.le (-u + ε₁ / 2)
      have hp2 := Real.rpow_nonneg hβ0.le (-(u + 1 / 2) + ε₁ / 2)
      gcongr
      · exact le_max_left _ _
      · exact le_max_left _ _
    have hBnd : ∀ (B : Field ℤ (Lie N)) (l' : ℕ), l' < 3 →
        termRowSum R Set.univ l' B e D ≠ ⊤ ∧ wlRowNorm R l' B e D ≠ ⊤ := fun B l' hl =>
      ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hCB1 Dt m hm l' hl B e).2,
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hCB1 Dt m hm l' hl B e).1⟩
    obtain ⟨H1, H2⟩ := large_case h hM hM0 R hβ1 hD0 hε₁ hCLo hCFo hCN hCPo (min_le_left _ _)
      (min_le_right _ _) hL4 hP1 hP2 e hFin hLocR hFarR hNormR hLipR hBnd hX hAf hA₂f hφ
    exact ⟨⟨H1.1, H1.2.trans (mul_le_mul_of_nonneg_right (by linarith) hX0)⟩,
      H2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) hX0))⟩
  · have hββ₀ : β ≤ β₀ := le_of_lt (not_le.1 hlarge)
    have hK₀Q : K₀ ≤ Q := Real.rpow_le_rpow (by linarith) (Real.log_le_log hβ0 hββ₀) hD0
    have hlow : β₀ ^ (-(u + 1 / 2)) ≤ Xb := rpow_lower hβ1 hββ₀ hw0 hε₁.le
    have hβ₀w : β₀ ^ (u + 1 / 2) * β₀ ^ (-(u + 1 / 2)) = 1 := by
      rw [← Real.rpow_add (by linarith)]; simp
    have hB2 : wlRowNorm R 2 A e (D + D) ≤ ENNReal.ofReal (|CB2| * β₀ ^ |CB2|) :=
      (hCB2 Dt m hm 2 (by norm_num) A e).1.trans (ENNReal.ofReal_le_ofReal (rpow_self_le hβ1 hββ₀))
    have hB1 : ∀ B, wlRowNorm R 2 B e D ≤ ENNReal.ofReal (|CB1| * β₀ ^ |CB1|) := fun B =>
      (hCB1 Dt m hm 2 (by norm_num) B e).1.trans (ENNReal.ofReal_le_ofReal (rpow_self_le hβ1 hββ₀))
    have hβ₀0 : 0 ≤ β₀ := by linarith
    have hCB1' : 0 ≤ |CB1| * β₀ ^ |CB1| := by positivity
    have hCB2' : 0 ≤ |CB2| * β₀ ^ |CB2| := by positivity
    refine ⟨?_, ?_⟩
    · obtain ⟨hs, hle⟩ := claim1_small h R (hFin A) hD0 hK₀ hX hφ hA₂f hB2 hCB2'
      refine ⟨hs, hle.trans ?_⟩
      calc dimL N ^ 3 * (K₀ * (2 * 2 ^ D * K₀)) * (|CB2| * β₀ ^ |CB2|)
          ≤ dimL N ^ 3 * (Q * (2 * 2 ^ D * Q)) * (|CB2| * β₀ ^ |CB2|) := by gcongr
        _ = Cs1 * β₀ ^ (-(u + 1 / 2)) := by
            rw [hCs1, mul_assoc _ (β₀ ^ (u + 1 / 2)), hβ₀w, mul_one]
        _ ≤ Cs1 * Xb := mul_le_mul_of_nonneg_left hlow hCs10
        _ ≤ (C1L + Cs1) * Xb := mul_le_mul_of_nonneg_right (by linarith) hX0
    · refine (claim2_small R A (A + grad φ) e D).trans ?_
      calc wlRowNorm R 2 (A + grad φ) e D + wlRowNorm R 2 A e D
          ≤ ENNReal.ofReal (|CB1| * β₀ ^ |CB1|) + ENNReal.ofReal (|CB1| * β₀ ^ |CB1|) :=
            add_le_add (hB1 _) (hB1 _)
        _ = ENNReal.ofReal (Cs2 * β₀ ^ (-(u + 1 / 2))) := by
            rw [← ENNReal.ofReal_add hCB1' hCB1', hCs2, mul_assoc _ (β₀ ^ (u + 1 / 2)), hβ₀w,
              mul_one]
            ring_nf
        _ ≤ ENNReal.ofReal ((C2L + Cs2) * Xb) := ENNReal.ofReal_le_ofReal
            ((mul_le_mul_of_nonneg_left hlow hCs20).trans
              (mul_le_mul_of_nonneg_right (by linarith) hX0))

end YMFlow.M2.Proofs.GaugeStep
