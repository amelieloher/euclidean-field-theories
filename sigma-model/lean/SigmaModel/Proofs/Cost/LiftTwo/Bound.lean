module

public import SigmaModel.Proofs.Cost.LiftTwo.Assembly
public import SigmaModel.Proofs.Cost.LiftTwo.Scales

/-! The quantitative summation of the signed lift differences (L4915). -/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace SigmaModel.CostLiftTwo

open FormCalc

noncomputable section

variable {n L J k : ℕ} [NeZero L] {t : ℕ → ℕ} [∀ i, NeZero (t i)]

local notation "XX" => rectChain t t
local notation "Mic" => Site (t 0) (t 0)
local notation "Λ" => (fun i : ℕ => LiftLabel (Site (t i) (t i)) n)
local notation "Ω" => TorusChain.LocHistory (rectChain t t) J n

/-- Inner square of collar width w. -/
@[expose] def inner {R : ℕ} (a : Site R R) (s w : ℕ) : Finset (Site R R) :=
  square (a + ((w : ZMod R), (w : ZMod R))) (s - 2*w)

theorem collar_bound (φ : ℝ → ℝ) (hL : 2 ≤ L) (D : ℕ → LiftStepData n L)
    (hk : (XX).IsCompatible (fun _ => ordinaryGrid φ L) k)
    (R : ℕ → ℝ) (hR : ∀ i < k, 0 ≤ R i)
    (hstep : ∀ i < k, ∀ (ω : Ω) a b,
      (XX).liftHistoryStep D ω i a b ≠ 0 →
        (XX).liftParentDist (ordinaryGrid φ L) i a.1 b.1 ≤ R i)
    (C : Ω → Matrix (Λ k) (Λ k) ℝ) (hAlt : ∀ ω, PinAlternating (C ω))
    (a : Mic) (s w : ℕ)
    (hcollar : (∑ i ∈ Finset.range k, (L : ℝ)^i*((L : ℝ)+R i)) +
        10*(L : ℝ)^k ≤ w)
    (hC : ∀ ω c d, C ω c d ≠ 0 → ∀ x : Mic,
      microAncestor (X := XX) (fun _ => ordinaryGrid φ L) k x = c.1 ∨
      microAncestor (X := XX) (fun _ => ordinaryGrid φ L) k x = d.1 →
      x ∈ inner a s w) :
    (∀ ω c d, C ω c d ≠ 0 → ∀ x : Mic,
      microAncestor (X := XX) (fun _ => ordinaryGrid φ L) k x = c.1 ∨
      microAncestor (X := XX) (fun _ => ordinaryGrid φ L) k x = d.1 →
      x ∈ inner a s (10*L^k)) ∧
    ∀ i < k, ∀ ω c d, difference D (fun _ => ordinaryGrid φ L) k i C ω c d ≠ 0 →
      ∀ x : Mic, microAncestor (X := XX) (fun _ => ordinaryGrid φ L) i x = c.1 ∨
      microAncestor (X := XX) (fun _ => ordinaryGrid φ L) i x = d.1 →
      x ∈ inner a s (10*L^i) := by
  let g := fun _ : ℕ => ordinaryGrid φ L
  let v := 10*L^k
  have hsum : 0 ≤ ∑ i ∈ Finset.range k, (L : ℝ)^i*((L : ℝ)+R i) :=
    Finset.sum_nonneg fun i hi => by have := hR i (Finset.mem_range.mp hi); positivity
  have hvw : v ≤ w := by
    have hv : (v : ℝ) = 10*(L : ℝ)^k := by simp [v]
    exact_mod_cast (show (v : ℝ) ≤ w by rw [hv]; linarith)
  constructor
  · intro ω c d hcd x hx
    have hy := hC ω c d hcd x hx
    apply square_collar hy hvw
    exact (ObsTorus.dist_le (Periods.square (t 0) (t 0)) (z := 0) (by simp)).trans
      (by simp [euclNorm])
  · intro i hi ω c d hcd x hx
    have hAlt' := difference_alt D g k i C hAlt ω
    have hn (u v' : Λ i) (huv : difference D g k i C ω u v' ≠ 0)
        (hx : microAncestor (X := XX) g i x = u.1) :
        x ∈ inner a s (10*L^i) := by
      obtain ⟨e,f,y,hef,hy,hdy⟩ := difference_near D φ (by omega) R hR hk hstep C ω hi
        u v' x hx huv
      have hy' := hC ω e f hef y (Or.inl hy)
      have hvi : 10*L^i ≤ v := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hi.le)
      have hviw := hvi.trans hvw
      apply square_collar hy' hviw
      rw [Nat.cast_sub hviw]
      have hs : (∑ j ∈ Finset.Ico i k, (L : ℝ)^j*((L : ℝ)+R j)) ≤
          ∑ j ∈ Finset.range k, (L : ℝ)^j*((L : ℝ)+R j) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro j hj
          exact Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
        · intro j hj _
          have := hR j (Finset.mem_range.mp hj)
          positivity
      have hp : (10*(L^i : ℕ) : ℝ) ≤ 10*(L : ℝ)^k := by
        exact_mod_cast hvi
      change ((XX).per 0).dist x y ≤ _
      push_cast at hp ⊢
      linarith
    rcases hx with hx | hx
    · exact hn c d hcd hx
    · exact hn d c (by rw [hAlt' d c]; exact neg_ne_zero.mpr hcd) hx

/-- After the copy bounds are available at all finer levels, the lift costs their
geometrically weighted sum. -/
theorem estimate (hn : 3 ≤ n) (hL : 2 ≤ L) (hR : 3 ≤ t 0)
    {β r m q Cstar Ccopy Cnorm M : ℝ} (hβ : 0 < β) (hq : 2 ≤ q)
    (hCcopy : 0 ≤ Ccopy) (hCnorm : 0 ≤ Cnorm)
    (φ : ℝ → ℝ) (b B Ag : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hB : ∀ i ≤ k, 1 ≤ B i)
    (hSeries : 1 + (∑ i ∈ Finset.range k, ρ^(k-i-1)*(B i/B k)^(1+Cstar)) ≤ M)
    (hc : (XX).IsCompatible (fun _ => ordinaryGrid φ L) J) (hk : k ≤ J)
    (hr : ∀ i < J, (ordinaryGrid φ L).IsRegular Ag ∧ 0 < b i)
    (D : ℕ → LiftStepData n L) (a : Mic) (s : ℕ)
    (C : Ω → Matrix (Λ k) (Λ k) ℝ) (hAlt : ∀ ω, PinAlternating (C ω))
    (hC : ∀ a b', (XX).IsLocFuture k (fun ω => C ω a b') ∧
      MemLp (fun ω => C ω a b') (ENNReal.ofReal q)
        ((XX).locHistoryLaw (fun _ => ordinaryGrid φ L) b β J))
    (hSmooth : ∀ i < k, LiftSmoothKernel ((D i).kernel XX i))
    (hMom : ∀ i < k,
      (∀ a b', MemLp (fun ω => difference D (fun _ => ordinaryGrid φ L) k i C ω a b')
        (ENNReal.ofReal q) ((XX).locHistoryLaw (fun _ => ordinaryGrid φ L) b β J)) ∧
      pairNorm ((XX).locHistoryLaw (fun _ => ordinaryGrid φ L) b β J) q
        (fun a b' ω => difference D (fun _ => ordinaryGrid φ L) k i C ω a b') ≤
        Cnorm * ρ^(k-i-1)*(L : ℝ)^(2*(k-i))*
        pairNorm ((XX).locHistoryLaw (fun _ => ordinaryGrid φ L) b β J) q
          (fun a b' ω => C ω a b'))
    (hSupp : ∀ ω c d, C ω c d ≠ 0 → ∀ x : Mic,
      microAncestor (X := XX) (fun _ => ordinaryGrid φ L) k x = c.1 ∨
      microAncestor (X := XX) (fun _ => ordinaryGrid φ L) k x = d.1 →
      x ∈ inner a s (10*L^k))
    (hDiffSupp : ∀ i < k, ∀ ω c d,
      difference D (fun _ => ordinaryGrid φ L) k i C ω c d ≠ 0 → ∀ x : Mic,
      microAncestor (X := XX) (fun _ => ordinaryGrid φ L) i x = c.1 ∨
      microAncestor (X := XX) (fun _ => ordinaryGrid φ L) i x = d.1 →
      x ∈ inner a s (10*L^i))
    (v : Config Mic n → ℝ)
    (hv : IsExteriorWeight (torusLaw β (t 0) (t 0) n) (square a s) m v)
    (V : Config Mic n → Idx Mic n 2 → ℝ) (hV : Measurable V)
    (hClass : ∀ᵐ η ∂torusLaw β (t 0) (t 0) n,
      IsClass (boxCls β (square a s) V η) (boxArr (square a s) V η))
    (hE : (∫⁻ η, hodgeEnergy (fun _ : square a s => r / Real.sqrt β)
      (boxCls β (square a s) V η) ∂torusLaw β (t 0) (t 0) n) ≤ 1)
    (hCopy : ∀ i ≤ k, ∀ F : Ω → Matrix (Λ i) (Λ i) ℝ,
      (∀ ω, PinAlternating (F ω)) →
      (∀ a b', (XX).IsLocFuture i (fun ω => F ω a b') ∧
        MemLp (fun ω => F ω a b') (ENNReal.ofReal q)
          ((XX).locHistoryLaw (fun _ => ordinaryGrid φ L) b β J)) →
      (∀ ω c d, F ω c d ≠ 0 → ∀ x : Mic,
        microAncestor (X := XX) (fun _ => ordinaryGrid φ L) i x = c.1 ∨
        microAncestor (X := XX) (fun _ => ordinaryGrid φ L) i x = d.1 →
        x ∈ inner a s (10*L^i)) →
      |costBoxPairing β (square a s) v (copyHat (fun _ => ordinaryGrid φ L) b i F) V| ≤
        Ccopy*((L : ℝ)^i)^2*(B i/β)*B i^Cstar*
          pairNorm ((XX).locHistoryLaw (fun _ => ordinaryGrid φ L) b β J) q
            (fun a b' ω => F ω a b')) :
    |costBoxPairing β (square a s) v ((XX).pinHatTwo D (fun _ => ordinaryGrid φ L) b k C) V| ≤
      Ccopy*(1+Cnorm)*M*((L : ℝ)^k)^2*(B k/β)*B k^Cstar*
        pairNorm ((XX).locHistoryLaw (fun _ => ordinaryGrid φ L) b β J) q
          (fun a b' ω => C ω a b') := by
  let g := fun _ : ℕ => ordinaryGrid φ L
  let μ := (XX).locHistoryLaw (n := n) g b β J
  have : IsProbabilityMeasure μ := (LocHistoryMarginals.proof n hn g Ag b β J XX hc hr).1
  let N := pairNorm μ q (fun a b' ω => C ω a b')
  let base := Ccopy*((L : ℝ)^k)^2*(B k/β)*B k^Cstar*N
  have hN : 0 ≤ N := by dsimp [N, pairNorm, Bg.MixedNorm.squareNorm]; positivity
  have hbase : 0 ≤ base := by dsimp [base]; have := hB k le_rfl; positivity
  have hq' : (2 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal hq
  let δ (i : Fin k) := ρ^(k-i.val-1)*(B i/B k)^(1+Cstar)
  have hδ (i : Fin k) : 0 ≤ δ i := by
    dsimp [δ]
    have := hB i i.isLt.le
    have := hB k le_rfl
    positivity
  have hTop := hCopy k le_rfl C hAlt hC hSupp
  have hDiff (i : Fin k) : |costBoxPairing β (square a s) v
      (copyHat g b i (difference D g k i C)) V| ≤ Cnorm*base*δ i := by
    have hoi := hCopy i i.isLt.le (difference D g k i C)
      (difference_alt D g k i C hAlt)
      (fun a b => ⟨difference_future D g hk C (fun a b => (hC a b).1) hSmooth
        i.isLt a b, (hMom i i.isLt).1 a b⟩) (hDiffSupp i i.isLt)
    refine hoi.trans ?_
    have hBi : 0 < B i := by linarith [hB i i.isLt.le]
    have hBk : 0 < B k := by linarith [hB k le_rfl]
    calc
      _ ≤ Ccopy*((L : ℝ)^i.val)^2*(B i/β)*B i^Cstar *
          (Cnorm * ρ^(k-i.val-1)*(L : ℝ)^(2*(k-i.val))*N) :=
        mul_le_mul_of_nonneg_left (hMom i i.isLt).2 (by positivity)
      _ = Cnorm*base*δ i := by
        dsimp [base, δ]
        have he := relative_budget (L := L) (a := Cstar) (C := Ccopy)
          (R := Cnorm*ρ^(k-i.val-1)) hβ hBi hBk i.isLt.le
        linear_combination N * he
  have hSum := sum_copied hn hR hβ g b Ag hr D k
    (fun i _ => ordinaryGrid_isLawful φ (by omega)) (fun i hi => hc i (hi.trans_le hk))
    hc C (fun a b' => (hC a b').2.mono_exponent hq')
    (fun i hi a b' => ((hMom i hi).1 a b').mono_exponent hq') (square a s)
    v hv V hV hClass hE base (fun i => Cnorm*base*δ i) hTop hDiff
  refine hSum.trans ?_
  have hS : 1 + ∑ i : Fin k, δ i ≤ M := by
    rw [show (∑ i : Fin k, δ i) =
      ∑ i ∈ Finset.range k, ρ^(k-i-1)*(B i/B k)^(1+Cstar) from
      Fin.sum_univ_eq_sum_range (fun i : ℕ => ρ^(k-i-1)*(B i/B k)^(1+Cstar)) k]
    exact hSeries
  have hS0 : 0 ≤ ∑ i : Fin k, δ i := Finset.sum_nonneg fun i _ => hδ i
  rw [← Finset.mul_sum]
  calc
    _ ≤ (1+Cnorm)*base*(1+∑ i : Fin k, δ i) := by
      nlinarith only [mul_nonneg hCnorm hbase, mul_nonneg hbase hS0]
    _ ≤ (1+Cnorm)*base*M := mul_le_mul_of_nonneg_left hS (by positivity)
    _ = _ := by dsimp [base, N]; ring

end
end SigmaModel.CostLiftTwo
