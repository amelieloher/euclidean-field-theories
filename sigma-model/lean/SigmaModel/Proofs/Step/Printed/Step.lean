module

public import SigmaModel.Statements.Step.Printed
public import SigmaModel.Statements.Step.Assembly
import SigmaModel.Proofs.Obs.Initial.Density
import SigmaModel.Proofs.Step.InitialHalf.Proof
import SigmaModel.Proofs.Step.Induction.StepErrors
import SigmaModel.Proofs.Step.Induction.Closed.Restore

/-! `StepPrinted.Stmt` (t.step, L2141-L2175). -/

public section

open scoped Matrix

namespace SigmaModel

/-- The induction of `Statements/Step/Assembly.lean`, keeping the constant `4` of the error. -/
theorem regularDensities_printed (hR : Restore.At) (hI : InitialDensity.Stmt)
    (hHalf : InitialDensityHalf.Stmt) (hE : StepErrors.Stmt) :
    StepPrinted.Stmt := by
  intro n 𝒞 hn
  by_cases hCl : 𝒞.IsValid
  swap
  · exact ⟨0, 1001, 1, by norm_num, one_pos, fun L _ 𝒯 κ C ε σ U _ hT =>
      absurd (hT.adapted 0).valid hCl⟩
  obtain ⟨Cs, hCs, m, L₀, P₁, hR⟩ := hR n 𝒞 64 hn hCl (by norm_num)
  obtain ⟨P₂, Clog, hClog, hE⟩ := hE n m hn
  refine ⟨max (max L₀ 2) ⌈4 * Cs⌉₊, max 1001 (max P₁ P₂), Clog,
    lt_of_lt_of_le (by norm_num) (le_max_left _ _), hClog, fun L hL 𝒯 κ C ε σ U h𝒯 hT hs hU => ?_⟩
  subst h𝒯
  simp only [max_le_iff] at hL
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL.1.2
  have hLs : 4 * Cs ≤ (L : ℝ) ^ 2 := by
    have h1 : 4 * Cs ≤ L := (Nat.le_ceil _).trans (by exact_mod_cast hL.2)
    nlinarith
  obtain ⟨W, -, hR⟩ := hR L hL.1.1 σ U
  obtain ⟨Kc, -, hR⟩ := hR W le_rfl
  obtain ⟨K, hK, hR⟩ := hR Kc le_rfl
  refine ⟨max 20 K, le_trans (by norm_num) (le_max_left _ _), fun C_L hC P D hP hD => ?_⟩
  simp only [max_le_iff] at hC hP
  obtain ⟨H₁, hR⟩ := hR P hP.2.1
  obtain ⟨H₂, hH₂, hE⟩ := hE L K P D hL.1.2 hK hP.2.2 hD
  let S := (𝒯.rules 𝒞.d 𝒞.R ε).geom
  have hroot : ∀ y μ ν, S.edge 0 y μ ν = if y = 0 ∧ μ = ν then √(1 - S.c₀) else 0 := by
    intro y μ ν
    change ε 0 (toLattice y) μ ν = _
    rw [hT.root, ← hT.c₀_eq]
    have : toLattice y = 0 ↔ y = 0 :=
      ⟨fun h => toLattice_injective (h.trans (by funext i; fin_cases i <;> rfl)), fun h => by
        rw [h]; funext i; fin_cases i <;> rfl⟩
    simp only [edgeScalar, this]
    rfl
  have hd : S.dStar < S.c₀ / 16 := hCl.d_lt.trans_eq (by rw [← hT.c₀_eq]; rfl)
  have hc : S.c₀ ≤ 1 := hT.c₀_eq.trans_le hCl.c₀_lt.le
  have hP1 : 1 ≤ P := le_trans (by norm_num) hP.1
  obtain ⟨H₃, hH₃, hI⟩ := hI 𝒯.n S hn hCl.d_pos hd hc hCl.radius_pos hroot L P D hL.1.2 hP1
  obtain ⟨H₄, _, hHalf⟩ := hHalf 𝒯.n S hn hCl.d_pos hd hc hCl.radius_pos hroot
    L P D hL.1.2 hP1
  refine ⟨max (max H₁ H₂) (max H₃ H₄),
    hH₃.trans_le ((le_max_left _ _).trans (le_max_right _ _)), fun H β N hH hβ _ => ?_⟩
  simp only [max_le_iff] at hH
  intro s
  have hinit := if h : stepH 𝒯.n L H N ≤ β then hI H β N hH.2.1 h
    else hHalf H β N hH.2.2 hβ (lt_of_not_ge h)
  obtain ⟨Kw, hY₀, hdens⟩ := hinit
  have hf := isFrame_basis (n := 𝒯.n) (by omega)
  let run := 𝒯.run 𝒞.d 𝒞.R ε W Kc s hf β ⟨0, 0, Kw⟩
  refine ⟨fun i => (run i).1, fun i => (run i).2, rfl, rfl, fun j => ?_⟩
  induction j with
  | zero =>
    refine fun _ _ => ⟨⟨fun i hi => ?_, fun X hX i hi w hw => ?_⟩, fun i hi => by omega⟩
    · obtain rfl : i = 0 := by omega
      exact ⟨hY₀.smooth, hY₀.cover, hY₀.translate, fun g _ => hY₀.square g (Finset.mem_univ g),
        hY₀.affine⟩
    · obtain rfl : i = 0 := by omega
      have hw' : (X.per 0).Long (max w (20 * s.M 0)) := by
        rcases max_choice w (20 * (s.M 0 : ℝ)) with h | h <;> rw [h]
        · exact hw
        · exact (hX.long 0 le_rfl).mono (mul_le_mul_of_nonneg_right hC.1 (Nat.cast_nonneg _))
      have key := (hdens 𝒯.sym _ (X.per 0) _ hT.sym_nonempty (le_max_right _ _) hw').mono le_rfl
        le_rfl (le_max_left _ _)
      rw [← X.gibbs_eq] at key
      exact key
  | succ j ih =>
    intro hj hr
    obtain ⟨⟨hB, hA⟩, hinc⟩ := ih (by omega) fun i hi => hr i (by omega)
    have hb := hr j j.lt_succ_self
    have hX := hT.isRegular_stepData (W := W) (Kc := Kc) (hs j) (hU j) hb
    have hRes := hR H hH.1.1 (s.N - j) (by change 1 ≤ N - j; omega) _ hX
    have hRes' : (𝒯.stepData 𝒞.d 𝒞.R ε W Kc s j (run j).1).Restores 𝒯.n m Cs K := by
      intro G G' _ _ D X r δ κ w hO
      obtain ⟨a, h⟩ := hRes ℝ G G' D X r δ κ w hO
      refine ⟨a, fun e v hf => ?_⟩
      obtain ⟨r1, r2, r3, r4, r5, -, -, r6⟩ := h e v hf
      exact ⟨r1, r2, r3, r4, r5, fun V => (r6 V).trans (Periods.strengthForm_real ..)⟩
    have one := oneStep hT (s := s) (W := W) (Kc := Kc) (Cs := Cs) (K := K) (i := j)
      (show L ≤ _ by rcases hs j with h | h <;> omega) hLs
      (by change 1 ≤ L; omega) (hU (j + 1))
      (hE H hH.1.2 (N - j) _ (by omega) hb.1 hb.2)
      hRes' (stepU_pos (by omega) (show 1 ≤ L by omega)
        (hH₃.trans_le hH.2.1) P _) (hB j le_rfl) hf
    obtain ⟨o1, o2, o3, o4⟩ := one
    refine ⟨⟨fun i hi => ?_, fun X hX i hi w hw => ?_⟩, fun i hi => ?_⟩
    · rcases Nat.lt_or_eq_of_le hi with h | rfl
      · exact hB i (by omega)
      · exact o1
    · rcases Nat.lt_or_eq_of_le hi with h | rfl
      · exact hA X (hX.mono j.le_succ) i (by omega) w hw
      · exact o4 _ _ (X.per j) (X.per (j + 1)) _ w (hX.compatible j j.lt_succ_self)
          ((hX.long (j + 1) le_rfl).mono (mul_le_mul_of_nonneg_right hC.2 (Nat.cast_nonneg _)))
          hw fun w hw => hA X (hX.mono j.le_succ) j le_rfl w hw
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hi) with h | rfl
      · exact hinc i h
      · exact ⟨o2.trans_eq (mul_assoc _ _ _).symm, o3⟩

/-- t.step with the constant `4` in the error of the strength. -/
theorem StepPrinted.proof : StepPrinted.Stmt :=
  regularDensities_printed (Restore.proof false) InitialDensity.proof InitialDensityHalf.proof
    StepErrors.proof

end SigmaModel
