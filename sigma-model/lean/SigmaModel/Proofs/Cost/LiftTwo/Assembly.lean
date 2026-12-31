module

public import SigmaModel.Proofs.Cost.LiftTwo.Support
public import SigmaModel.Proofs.Cost.LiftTwo.Pairing

/-! The coefficient and pairing telescope at L4915, in the absolute level labels. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal

namespace SigmaModel.CostLiftTwo

open FormCalc

noncomputable section

variable {n L J : ℕ} [NeZero L] {t : ℕ → ℕ} [∀ i, NeZero (t i)]

local notation "XX" => rectChain t t
local notation "Mic" => Site (t 0) (t 0)
local notation "Λ" => (fun i : ℕ => LiftLabel (Site (t i) (t i)) n)
local notation "Ω" => TorusChain.LocHistory (rectChain t t) J n

/-- A copy at an absolute level, followed by rotation evaluation and forward integration. -/
def copyHat (g : ℕ → StepGrid) (b : ℕ → ℝ) (i : ℕ)
    (C : Ω → Matrix (Λ i) (Λ i) ℝ) (η : Config Mic n) (I : Idx Mic n 2) : ℝ :=
  (XX).liftHat g b (fun ω => pinTwo (readTensor (ancestorLabel (X := XX) g i) (C ω)) (ω 0) I) η

/-- The cast between the depth-based labels in CostLabelTwoCopy and absolute levels. -/
def depthLabel (i : ℕ) : Λ (0+i) ≃ Λ i :=
  Equiv.prodCongr (Equiv.cast (congrArg (XX).Grp (Nat.zero_add i))) (Equiv.refl _)

theorem copyHat_eq (g : ℕ → StepGrid) (b : ℕ → ℝ) (i : ℕ)
    (C : Ω → Matrix (Λ i) (Λ i) ℝ) :
    copyHat g b i C = fun η I => (XX).liftHat g b
      (fun ω => costTwoAction ((XX).liftCopy g 0 i)
        ((C ω).submatrix (depthLabel i) (depthLabel i)) (ω 0) I) η := by
  funext η I
  unfold copyHat
  congr 1
  funext ω
  have h := copied_tensor (t := t) g i (C ω)
  have h' := costAction_eq ((XX).liftCopy g 0 i)
    ((C ω).submatrix (depthLabel i) (depthLabel i)) (ω 0 : Config Mic n)
  exact (congrArg (fun C => pinTwo C (ω 0) I) h.symm).trans (congrFun h' I).symm

theorem pairNorm_depth (μ : Measure Ω) (q : ℝ) (i : ℕ)
    (C : Ω → Matrix (Λ i) (Λ i) ℝ) :
    pairNorm μ q (fun a b ω => C ω (depthLabel i a) (depthLabel i b)) =
      pairNorm μ q (fun a b ω => C ω a b) := by
  unfold pairNorm Bg.MixedNorm.squareNorm
  have h := Fintype.sum_equiv (Equiv.prodCongr (depthLabel (n := n) (t := t) i) (depthLabel i))
    (fun a => lpNorm (fun ω => C ω (depthLabel i a.1) (depthLabel i a.2))
      (ENNReal.ofReal q) μ ^ 2)
    (fun a => lpNorm (fun ω => C ω a.1 a.2) (ENNReal.ofReal q) μ ^ 2) (fun _ => rfl)
  rw [h]

theorem resampling_depth (g : ℕ → StepGrid) (i : ℕ) (a a' : Λ (0+i)) (x : Mic) :
    x ∈ (XX).liftResamplingSites g i {a.1,a'.1} ↔
      microAncestor (X := XX) g i x = (depthLabel i a).1 ∨
        microAncestor (X := XX) g i x = (depthLabel i a').1 := by
  classical
  simp only [TorusChain.liftResamplingSites, Finset.mem_filter, Finset.mem_univ,
    Finset.mem_insert, Finset.mem_singleton, true_and, microAncestor, depthLabel,
    Equiv.prodCongr_apply]
  constructor
  · rintro (h | h)
    · exact Or.inl (congrArg _ h)
    · exact Or.inr (congrArg _ h)
  · rintro (h | h)
    · exact Or.inl ((Equiv.cast _).injective h)
    · exact Or.inr ((Equiv.cast _).injective h)

theorem difference_alt (D : ℕ → LiftStepData n L) (g : ℕ → StepGrid) (k i : ℕ)
    (C : Ω → Matrix (Λ k) (Λ k) ℝ) (hC : ∀ ω, PinAlternating (C ω)) (ω : Ω) :
    PinAlternating (difference D g k i C ω) := by
  have h₁ := tensor_alternating ((XX).pinProduct D i k ω) (C ω) (hC ω)
  have h₂ := tensor_alternating ((XX).pinProduct D (i+1) k ω) (C ω) (hC ω)
  intro a b
  simp only [difference, readTensor, Matrix.sub_apply, Matrix.submatrix_apply, lifted]
  rw [h₁ a b, h₂ (parentLabel g i a) (parentLabel g i b)]
  ring

/-- Sum the copied layers under the common conditional pairing. -/
theorem sum_copied (hn : 3 ≤ n) (hR : 3 ≤ t 0) {β r m : ℝ} (hβ : 0 < β)
    (g : ℕ → StepGrid) (b Ag : ℕ → ℝ)
    (hr : ∀ i < J, (g i).IsRegular Ag ∧ 0 < b i)
    (D : ℕ → LiftStepData n L) (k : ℕ)
    (hg : ∀ i < k, (g i).IsLawful) (hc : (XX).IsCompatible g k)
    (hcompat : (XX).IsCompatible g J)
    (C : Ω → Matrix (Λ k) (Λ k) ℝ)
    (hC : ∀ a b', MemLp (fun ω => C ω a b') 2 ((XX).locHistoryLaw g b β J))
    (hd : ∀ i < k, ∀ a b', MemLp (fun ω => difference D g k i C ω a b') 2
      ((XX).locHistoryLaw g b β J))
    (Q : Finset Mic) (v : Config Mic n → ℝ)
    (hv : IsExteriorWeight (torusLaw β (t 0) (t 0) n) Q m v)
    (V : Config Mic n → Idx Mic n 2 → ℝ) (hV : Measurable V)
    (hClass : ∀ᵐ η ∂torusLaw β (t 0) (t 0) n, IsClass (boxCls β Q V η) (boxArr Q V η))
    (hE : (∫⁻ η, hodgeEnergy (fun _ : Q => r / Real.sqrt β) (boxCls β Q V η)
      ∂torusLaw β (t 0) (t 0) n) ≤ 1)
    (A : ℝ) (a : Fin k → ℝ)
    (hTop : |costBoxPairing β Q v (copyHat g b k C) V| ≤ A)
    (hDiff : ∀ i : Fin k, |costBoxPairing β Q v
      (copyHat g b i (difference D g k i C)) V| ≤ a i) :
    |costBoxPairing β Q v ((XX).pinHatTwo D g b k C) V| ≤ A + ∑ i, a i := by
  classical
  let μ := (XX).locHistoryLaw (n := n) g b β J
  let ν := torusLaw β (t 0) (t 0) n
  let : IsProbabilityMeasure μ := (LocHistoryMarginals.proof n hn g Ag b β J XX hcompat hr).1
  let F : Fin (k+1) → Ω → Matrix (Λ 0) (Λ 0) ℝ :=
    Fin.lastCases (fun ω => readTensor (ancestorLabel (X := XX) g k) (C ω))
      (fun i ω => readTensor (ancestorLabel (X := XX) g i) (difference D g k i C ω))
  have hF (i : Fin (k+1)) (a b' : Λ 0) : MemLp (fun ω => F i ω a b') 2 μ := by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa [F, readTensor] using
        hC (ancestorLabel (X := XX) g k a) (ancestorLabel (X := XX) g k b')
    · simpa [F, readTensor] using
        hd i i.isLt (ancestorLabel (X := XX) g i a) (ancestorLabel (X := XX) g i b')
  let W (i : Fin (k+1)) (η : Config Mic n) (I : Idx Mic n 2) :=
    (XX).liftHat g b (fun ω => pinTwo (F i ω) (ω 0) I) η
  have hW (i : Fin (k+1)) : MemLp (fun η => arr (W i η)) 2 ν :=
    hat_field_memLp hn g b Ag β hr (F i) (hF i)
  have hInt (i : Fin (k+1)) (I : Idx Mic n 2) :
      Integrable (fun ω : Ω => pinTwo (F i ω) (ω 0) I) μ := by
    have h := pinTwo_memLp (G := Mic) μ 2 (fun ω => (ω 0 : Config Mic n))
      (measurable_pi_apply _) (F i) (by simpa using hF i) I
    have h' : MemLp (fun ω : Ω => pinTwo (F i ω) (ω 0) I) 2 μ := by
      rw [show ENNReal.ofReal 2 = 2 by norm_num] at h
      exact h
    exact h'.integrable (by norm_num)
  have he (ω : Ω) (I : Idx Mic n 2) :
      pinTwo (liftTensor ((XX).pinProduct D 0 k ω) (C ω)) (ω 0) I =
        ∑ i : Fin (k+1), pinTwo (F i ω) (ω 0) I := by
    have hsum := pinTwo_sum Finset.univ (fun i => F i ω) (ω 0 : Config Mic n) I
    rw [← hsum]
    congr 1
    rw [Fin.sum_univ_castSucc]
    simpa [F, add_comm, lifted] using telescope D g k hg hc C ω
  have hAe (I : Idx Mic n 2) : (fun η => (XX).pinHatTwo D g b k C η I) =ᵐ[ν]
      fun η => ∑ i, W i η I := by
    have h := hat_integral_sum Finset.univ (by omega : 2 ≤ n) g b Ag β hr
      (fun i ω => pinTwo (F i ω) (ω 0) I) (fun i => hInt i I)
    rw [LocReflectionProof.rectangular_marginal_zero t t g b β (by omega)] at h
    simpa only [W, TorusChain.pinHatTwo, he] using h
  have heq : (XX).pinHatTwo D g b k C =ᵐ[ν] fun η I => ∑ i, W i η I := by
    filter_upwards [ae_all_iff.2 hAe] with η hη
    exact funext hη
  rw [pairing_congr_ae (by omega : 0 < n) β Q v _ _ V heq]
  obtain ⟨V', hV', heV⟩ := test_extension β Q V
    (test_restriction_memLp (by omega : 0 < n) β r Q V hV hClass hE)
  have hpair (U : Config Mic n → Idx Mic n 2 → ℝ) :
      costBoxPairing β Q v U V = costBoxPairing β Q v U V' := by
    unfold costBoxPairing boxCls
    simp_rw [heV]
  rw [hpair]
  let bound : Fin (k+1) → ℝ := Fin.lastCases A a
  have hb (i : Fin (k+1)) : |costBoxPairing β Q v (W i) V'| ≤ bound i := by
    rw [← hpair]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have hw : W (Fin.last k) = copyHat g b k C := by
        funext η I
        simp [W, F, copyHat]
      rw [hw]
      simpa only [bound, Fin.lastCases_last] using hTop
    · have hw : W j.castSucc = copyHat g b j (difference D g k j C) := by
        funext η I
        simp [W,F,copyHat]
      rw [hw]
      simpa only [bound, Fin.lastCases_castSucc] using hDiff j
  have h := CostLabelPairingSum.proof n (t 0) 2 (k+1) hR β hβ Q v
    hv.measurable hv.nonneg hv.bounded V' W hV' hW bound hb
  simpa [bound, Fin.sum_univ_castSucc, add_comm] using h

end
end SigmaModel.CostLiftTwo




