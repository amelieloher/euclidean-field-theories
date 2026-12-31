module

public import SigmaModel.Statements.FieldLimit.DriftPatch
public import SigmaModel.Proofs.Drift.SetupExists.Closed.RegularSetupExists
public import SigmaModel.Proofs.FieldLimit.Patch.Patch
public import SigmaModel.Proofs.Lift.ProductGradient.Family
public import SigmaModel.Proofs.Loc.PrefixExtension.Margin
public import SigmaModel.Proofs.Cost.TraceLow.Scales
public import SigmaModel.Proofs.FieldLimit.ValueApprox.DirectionPrefix
public import SigmaModel.Statements.Lift.Assembly
public import SigmaModel.Statements.Loc.Prefix
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # FieldDriftPatch comparison period (L7906–L7911, L8077–L8082).
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal

namespace SigmaModel.FieldDriftPatchAux

/-- `liftRegularHistory_exists` on a square torus, with one sequence of sides. -/
private theorem history_square {n L : ℕ} [NeZero L] (hn : 3 ≤ n)
    (hL : 2 ≤ L) {φ : ℝ → ℝ} (P D C_L H M₀ : ℝ)
    (hM₀ : 0 ≤ M₀) (hH : 2 ≤ H) (Pper : ℝ) (hP : 4 < Pper) : ∃ B₀ : ℝ, 1 < B₀ ∧
    ∀ (K : StepRules) (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n) (s : StepScales n),
      K.grid = (fun _ => ordinaryGrid φ L) → LocChordScales s L P D H M₀ β b B →
      (∀ j ≤ s.N, K.HasPrefix s C_L β b Y j) →
      ∀ (m₀ j t : ℕ) [NeZero t], 3 ≤ t → B₀ ≤ B m₀ →
      LocMarginAt L s.N m₀ j t t (B m₀) Pper →
      ∃ (J : ℕ) (T : ℕ → ℕ) (_ : ∀ k, NeZero (T k)), T 0 = t ∧
        LiftRegularHistory (L := L) K H P D C_L M₀ β Pper s b B Y T T J m₀ := by
  obtain ⟨B₀, hB₀, h⟩ := LocPrefixExtension.proof n L hn hL (max C_L 3)
    (le_max_right _ _) P D M₀ H hM₀ hH 1 1 one_pos one_pos Pper (by linarith)
  refine ⟨B₀, hB₀, ?_⟩
  intro K β b B Y s hg hsc hY m₀ j t _ ht hB hm
  have hsc' := hsc
  obtain ⟨hs, hβ, -, hst⟩ := hsc
  subst hs
  obtain ⟨J, hJ, hlag, hk⟩ := h β hβ B b (fun k hk => (hst k hk).2) m₀ j t t ht ht hB hm
  obtain ⟨t', rfl⟩ := (pow_dvd_pow L hJ).trans hm.2.2.1
  have it : NeZero t' := ⟨fun h => NeZero.ne (L ^ J * t') (by simp [h])⟩
  have side (u : ℕ) {k : ℕ} (hk : k ≤ J) :
      ((L ^ J * u : ℕ) : ℝ) / (L : ℝ) ^ k = (L : ℝ) ^ (J - k) * u := by
    have h0 : (L : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast NeZero.ne L)
    rw [div_eq_iff h0]; push_cast
    rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel hk]
  refine ⟨J, towerSide L t' J, inferInstance, rfl, hsc', ?_, ht, ht,
    by have := hlag m₀ le_rfl; omega, ⟨j, hJ, hm⟩, hY⟩
  rw [hg]
  refine rectChain_isAdmitted φ L t' t' J _ C_L (hJ.trans hm.2.1) fun k hkJ => ?_
  obtain ⟨-, -, -, h1, h2⟩ := hk k hkJ
  rw [side _ hkJ] at h1 h2
  have := mul_le_mul_of_nonneg_right (le_max_left C_L 3) (Nat.cast_nonneg (α := ℝ)
    ((⟨L, H, P, D, gridTop n L H β⟩ : StepScales n).M k))
  exact ⟨this.trans h1, this.trans h2⟩

/-- The collar is shorter than any power of the strength. -/
private theorem collar_small (C : ℝ) (hC : 0 < C) : ∃ X : ℝ, 1 ≤ X ∧ ∀ x ≥ X,
    4 * (21 + C * Real.log (2 + x) ^ 18) ≤ x := by
  have h := (Real.isLittleO_pow_log_id_atTop (n := 18)).bound (show 0 < (8 * C)⁻¹ by positivity)
  obtain ⟨X, hX⟩ := eventually_atTop.1 h
  refine ⟨max X 200, by linarith [le_max_right X 200], fun x hx => ?_⟩
  have h1 : X ≤ 2 + x := by linarith [le_max_left X 200]
  have h2 : (200 : ℝ) ≤ x := (le_max_right _ _).trans hx
  have h3 := hX (2 + x) h1
  simp only [id, Real.norm_eq_abs, abs_of_pos (show (0 : ℝ) < 2 + x by linarith)] at h3
  have h4 := (le_abs_self _).trans h3
  have h5 : C * Real.log (2 + x) ^ 18 ≤ (2 + x) / 8 := by
    calc _ ≤ C * ((8 * C)⁻¹ * (2 + x)) := by gcongr
      _ = _ := by field_simp
  linarith

/-- Cells in the middle half of a planar square stay inside the collar on the torus. -/
private theorem cell_in_collar {P s J pad : ℕ} (hpad : 4 * pad ≤ J) (y : Lattice)
    (h : square (fieldCorner 0 0 s y) s ⊆ square (fieldCorner 0 0 (J / 4) (fun _ => 1)) (J / 2)) :
    square (fieldCorner P P s y) s ⊆
      square ((0 : Site P P) + ((pad : ZMod P), (pad : ZMod P))) (J - 2 * pad) := by
  intro x hx
  simp only [square, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hx
  obtain ⟨⟨i, j⟩, ⟨hi, hj⟩, rfl⟩ := hx
  have h0 : fieldCorner 0 0 s y + ((i : ZMod 0), (j : ZMod 0)) ∈
      square (fieldCorner 0 0 (J / 4) (fun _ => 1)) (J / 2) := h (by
    simp only [square, Finset.mem_image, Finset.mem_product, Finset.mem_range]
    exact ⟨(i, j), ⟨hi, hj⟩, rfl⟩)
  simp only [square, Finset.mem_image, Finset.mem_product, Finset.mem_range] at h0
  obtain ⟨⟨i', j'⟩, ⟨hi', hj'⟩, he⟩ := h0
  have e1 : ((J / 4 : ℕ) : ℤ) + i' = (s : ℤ) * y 0 + i := by
    have h1 := congrArg Prod.fst he
    have h2 : Int.cast (R := ZMod 0) (((J / 4 : ℕ) : ℤ) + i') =
        Int.cast (R := ZMod 0) ((s : ℤ) * y 0 + i) := by
      push_cast; simpa [fieldCorner, Bg.reduceSite] using h1
    exact Int.modEq_zero_iff.1 ((ZMod.intCast_eq_intCast_iff _ _ 0).1 h2)
  have e2 : ((J / 4 : ℕ) : ℤ) + j' = (s : ℤ) * y 1 + j := by
    have h1 := congrArg Prod.snd he
    have h2 : Int.cast (R := ZMod 0) (((J / 4 : ℕ) : ℤ) + j') =
        Int.cast (R := ZMod 0) ((s : ℤ) * y 1 + j) := by
      push_cast; simpa [fieldCorner, Bg.reduceSite] using h1
    exact Int.modEq_zero_iff.1 ((ZMod.intCast_eq_intCast_iff _ _ 0).1 h2)
  simp only [square, Finset.mem_image, Finset.mem_product, Finset.mem_range]
  refine ⟨(J / 4 + i' - pad, J / 4 + j' - pad), ⟨by simp only at hi'; omega,
    by simp only at hj'; omega⟩, ?_⟩
  have f1 : ((pad + (J / 4 + i' - pad) : ℕ) : ℤ) = (s : ℤ) * y 0 + i := by
    rw [← e1]; push_cast; omega
  have f2 : ((pad + (J / 4 + j' - pad) : ℕ) : ℤ) = (s : ℤ) * y 1 + j := by
    rw [← e2]; push_cast; omega
  have g1 := congrArg (Int.cast : ℤ → ZMod P) f1
  have g2 := congrArg (Int.cast : ℤ → ZMod P) f2
  push_cast at g1 g2
  ext
  · simpa [fieldCorner, Bg.reduceSite] using g1
  · simpa [fieldCorner, Bg.reduceSite] using g2

/-- All hypotheses of `FieldDyadicDrift.Stmt` come from named statements, on a dyadic period that
`FieldTransfer.Stmt` accepts, with `β₀, c₀` before the mollifier and `C, M` before `β, R, r`. -/
theorem dyadic_supplied (hD : FieldDyadicDrift.Stmt) :
    ∀ (n : ℕ), 3 ≤ n → ∃ L₀ : ℕ, 4 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∀ a : ℝ, 0 < a → ∃ β₀ c₀ : ℝ, 0 < β₀ ∧ 0 < c₀ ∧
    ∀ c ≥ c₀, ∀ (ρ : ℝ → ℝ) (ζ h : E2 → ℝ),
      IsMobMollifier ρ → IsFieldCutoff ζ → IsAnchorWeight h →
    ∃ C M : ℝ, 0 < C ∧ 1 ≤ M ∧
    ∀ (β : ℝ) (R : ℕ) [NeZero R] (r B : ℝ), IsFieldRange n a β₀ M β R r B →
    ∀ S : ℕ → ℝ, (∀ i ≤ fieldLevel L r B, IsRemaining n β ((L : ℝ) ^ i) (S i)) →
    let k := fieldLevel L r B
    let m := fieldSide L r B
    1 ≤ m ∧
    ∃ (P : ℕ) (_ : NeZero P), 3 ≤ P ∧ IsDyadic P ∧
      (R : ℝ) / Real.sqrt 2 ≤ P ∧ (P : ℝ) ≤ Real.sqrt 2 * R ∧
    ∃ (J : ℕ) (o : Lattice), 4 * (L ^ J + 2) ≤ R ∧
    (∀ z : Lattice, Bg.latticeRadius z ≤ 4 * m ^ 2 →
      square (fieldCorner 0 0 (L ^ k) (o + z)) (L ^ k) ⊆
        square (fieldCorner 0 0 (L ^ J / 4) (fun _ => 1)) (L ^ J / 2)) ∧
    ∀ (V : (Site P P → Amb n) → ℝ), ContDiff ℝ (⊤ : ℕ∞) V →
      (∀ q, V (ambient q) = torusEnergy β q) →
    ∀ f : E2 → ℝ, ContDiff ℝ 4 f → fieldJet 4 f < (⊤ : ℝ≥0∞) →
      eLpNorm (pointDual β r (square (0 : Site P P) (L ^ J)) (fieldDriftSource β r V
        (fun f q => fieldSmoothAmbient (n := n) (L := L) ρ c S k m ζ h f
          (fun x => q (fieldCorner P P (L ^ k) o + x))) f))
        (ENNReal.ofReal 8) (torusLaw β P P n) ≤ ENNReal.ofReal (C / m) * fieldJet 4 f := by
  obtain ⟨φ, hφ⟩ := CostTraceLow.exists_bump
  intro n hn
  obtain ⟨Ag, F, cg, cs, Cst, L₁, hcg, hcs, hCst, hL₁, hS⟩ := RegularSetupExists.proof n hn φ hφ
  obtain ⟨L₂, hL₂, hD⟩ := hD n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨L₃, hF⟩ := LiftFamilyExists.proof n hn φ Ag F hφ
  refine ⟨max L₁ (max L₂ L₃), by omega, fun L _ hL hd a ha => ?_⟩
  have hL4 : 4 ≤ L := by omega
  obtain ⟨K, A, σ, κ, Cf, O, ε, hA, hr, P₁, hP₁, hS⟩ := hS L (by omega) hd
  obtain ⟨D₁, hD₁, hS⟩ := hS P₁ le_rfl
  obtain ⟨H₁, M₀, hH₁, hM₀, hS⟩ := hS D₁ le_rfl
  obtain ⟨c₁, C₁, hc₁, hcC, hF⟩ := hF L (by omega)
    (((le_max_right _ _).trans (le_max_right _ _)).trans hL) hd K A σ (by linarith) hr
  obtain ⟨H₂, hH₂, hD⟩ := hD L (by omega) hd K A σ (by linarith) hr κ Cf O ε P₁ D₁ M₀ hP₁ hM₀
  have hH : 2 ≤ max H₁ H₂ := hH₁.trans (le_max_left _ _)
  obtain ⟨d, hF⟩ := hF P₁ D₁ (max H₁ H₂) M₀ hP₁ hH hM₀
  obtain ⟨c₀, hc₀, hD⟩ := hD (max H₁ H₂) (le_max_right _ _) d c₁ C₁ hc₁ hcC
  refine ⟨max H₁ H₂, c₀, by linarith, hc₀, fun c hc ρ ζ h hρ hζ hh => ?_⟩
  obtain ⟨Ms, q, Jmin, hMs, hq, hD⟩ := hD c hc ρ ζ h hρ hζ hh 8 (by norm_num)
  obtain ⟨Cjet, Cscore, P₂, hCs, hP₂, hF⟩ := hF Ms hMs
  obtain ⟨C, P₃, hC, hP₃, hD⟩ := hD Jmin le_rfl Cjet (Cscore q) (hCs q hq)
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = max (max P₂ P₃) 5 := ⟨_, rfl⟩
  have hQ2 : P₂ ≤ Q := by rw [hQ]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hQ3 : P₃ ≤ Q := by rw [hQ]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hQ5 : 5 ≤ Q := by rw [hQ]; exact le_max_right _ _
  obtain ⟨B₁, hB₁, hF⟩ := hF Q hQ2
  obtain ⟨B₂, hB₂, hD⟩ := hD Q hQ3
  obtain ⟨B₃, hB₃, hE⟩ := history_square (L := L) hn (by omega) (φ := φ) P₁ D₁ A (max H₁ H₂) M₀
    hM₀.le hH Q (by linarith)
  obtain ⟨B₄, hB₄, hP⟩ := FieldPatch.proof n L hn hL4 hd (max H₁ H₂) a Q hH ha (by linarith)
  obtain ⟨X, hX1, hX⟩ := collar_small C hC
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = max (max (max B₁ (4 * B₂)) (max B₃ B₄)) X := ⟨_, rfl⟩
  have m1 : B₁ ≤ M := by
    rw [hM]
    exact ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have m2 : 4 * B₂ ≤ M := by
    rw [hM]
    exact ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have m3 : B₃ ≤ M := by
    rw [hM]
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have m4 : B₄ ≤ M := by
    rw [hM]
    exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have m5 : X ≤ M := by rw [hM]; exact le_max_right _ _
  refine ⟨C, M, hC, by linarith, ?_⟩
  intro β R _ r B hrange S₀ hS₀ k m
  obtain ⟨hβ, hR3, haR, hMr, hMB, hrem⟩ := hrange
  obtain ⟨b, S, Y, hs⟩ := hS (max H₁ H₂) (le_max_left _ _) β hβ
  obtain ⟨P, hP3, hPd, hPl, hPu, J, a₀, o, hjJ, hJN, hmarg, ⟨bJ, hbJ, hbJB⟩, hdvd, hsize, hcells,
    hmid⟩ := hP β r B (m4.trans hMB) hrem R hR3 haR
  have hkj : k ≤ k + ⌈Real.log (100 * m ^ 2) / Real.log L⌉₊ := Nat.le_add_right _ _
  have hkJ : k < J := lt_of_le_of_lt hkj hjJ
  have hSk := (hs.strength k (hkJ.le.trans hJN)).2.1
  have hSJ := (hs.strength J hJN).2.1
  have hSJ' : S J = bJ := isRemaining_unique hn hSJ hbJ
  -- the strength at the level of the cells is at least `B`
  have hBk : B ≤ S k := by
    refine ((logLength_strictMonoOn hn).le_iff_le hrem.2.2.1 hSk.2.2.1).1 ?_
    rw [hSk.2.2.2, hrem.2.2.2]
    have hLr : ((L : ℝ) ^ k) ≤ r := by
      have hr1 := hrem.1
      have hB1 : (1 : ℝ) ≤ B := by linarith
      have hmin : 1 ≤ fieldMin r B := le_min hr1 (Real.one_le_rpow hB1 (by norm_num))
      have hminr : fieldMin r B ≤ r := min_le_left _ _
      have hL1 : (1 : ℝ) < L := by exact_mod_cast (by omega : 1 < L)
      have hlog : 0 < Real.log L := Real.log_pos hL1
      have h1 : (k : ℝ) ≤ Real.log (r / fieldMin r B) / Real.log L := by
        refine Nat.floor_le (div_nonneg (Real.log_nonneg ?_) hlog.le)
        rw [le_div_iff₀ (by linarith)]; linarith
      have h2 : (k : ℝ) * Real.log L ≤ Real.log r := by
        rw [le_div_iff₀ hlog] at h1
        exact h1.trans (Real.log_le_log (by positivity) (div_le_self (by linarith) hmin))
      rw [← Real.log_le_log_iff (by positivity) (by linarith), Real.log_pow]
      exact h2
    have := Real.log_le_log (by positivity) hLr
    linarith
  have hPne : NeZero P := ⟨by omega⟩
  have hmk := hmarg k hkj (S k) hSk
  have hchord : LocChordScales (⟨L, max H₁ H₂, P₁, D₁, gridTop n L (max H₁ H₂) β⟩ : StepScales n)
      L P₁ D₁ (max H₁ H₂) M₀ β b S := ⟨rfl, hβ, hs.strength_zero, hs.strength⟩
  obtain ⟨J', T, hT, hT0, hist⟩ := hE K β b S Y _ hs.grid hchord hs.prefix k J P hP3
    (m3.trans (hMB.trans hBk)) hmk
  subst hT0
  have hm : 1 ≤ m := by
    have hround := FieldScaleAux.field_rounding (L := L) (r := r) (B := B)
      (by exact_mod_cast (show 1 < L by omega)) hrem.1 (by linarith)
    exact hround.1.trans hround.2.1
  refine ⟨hm, T 0, hPne, hP3, hPd, hPl, hPu, J, o, hsize,
    fun z hz => (hcells z hz).trans hmid, ?_⟩
  obtain ⟨Rem, hF⟩ := hF ⟨L, max H₁ H₂, P₁, D₁, gridTop n L (max H₁ H₂) β⟩ β b S Y κ Cf k hs.form
    hs.tower hs.liftSpinActionInput hchord (hkJ.le.trans hJN) (m1.trans (hMB.trans hBk))
  obtain ⟨hfam, hscore⟩ := hF Jmin
  have hpad : 4 * (L ^ k * (20 + ⌈C * Real.log (2 + S k) ^ 18⌉₊)) ≤ L ^ J := by
    have hx : X ≤ S k := m5.trans (hMB.trans hBk)
    have hx1 : 1 ≤ S k := hX1.trans hx
    have h1 := hX (S k) hx
    have h2 : (⌈C * Real.log (2 + S k) ^ 18⌉₊ : ℝ) < C * Real.log (2 + S k) ^ 18 + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg hC.le (Even.pow_nonneg (by decide) _))
    have h3 : S k ≤ S k ^ Q := by
      simpa using Real.rpow_le_rpow_of_exponent_le hx1 (show (1 : ℝ) ≤ Q by linarith)
    have h4 := hmk.2.2.2.2
    have h5 : (4 * (20 + ⌈C * Real.log (2 + S k) ^ 18⌉₊) : ℝ) ≤ (L : ℝ) ^ (J - k) := by linarith
    have h6 : 4 * (20 + ⌈C * Real.log (2 + S k) ^ 18⌉₊) ≤ L ^ (J - k) := by exact_mod_cast h5
    calc _ = L ^ k * (4 * (20 + ⌈C * Real.log (2 + S k) ^ 18⌉₊)) := by ring
      _ ≤ L ^ k * L ^ (J - k) := Nat.mul_le_mul_left _ h6
      _ = L ^ J := by rw [← pow_add, Nat.add_sub_cancel' hkJ.le]
  intro V hV hVe f hf hjet
  have heq (i : ℕ) (hi : i ≤ k) : S i = S₀ i :=
    isRemaining_unique hn (hs.strength i (hi.trans (hkJ.le.trans hJN))).2.1 (hS₀ i hi)
  have hDir := FieldValueProof.mobDirection_prefix (n := n) (L := L) ρ c k heq
  have hY : (fun (f : E2 → ℝ) (q : Site (T 0) (T 0) → Amb n) =>
    fieldSmoothAmbient (n := n) (L := L) ρ c S k m ζ h f
      (fun x => q (fieldCorner (T 0) (T 0) (L ^ k) o + x))) =
    (fun f q => fieldSmoothAmbient (n := n) (L := L) ρ c S₀ k m ζ h
      f (fun x => q (fieldCorner (T 0) (T 0) (L ^ k) o + x))) := by
    funext f q
    unfold fieldSmoothAmbient
    rw [heq k le_rfl, hDir]
  rw [← hY]
  exact hD β r B b S Y J' T hs hrem (by linarith) hist _ hfam (hscore J' T T hist q hq) o 0 J
    (by rw [hSJ']; linarith) hmk
    (fun z hz => cell_in_collar hpad (o + z) ((hcells z hz).trans hmid)) V hV hVe f hf hjet

end SigmaModel.FieldDriftPatchAux
