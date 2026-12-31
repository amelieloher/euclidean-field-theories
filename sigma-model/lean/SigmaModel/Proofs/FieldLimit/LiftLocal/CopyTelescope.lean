module

public import SigmaModel.Proofs.FieldLimit.LiftLocal.ProjectCopy
public import SigmaModel.Proofs.FieldLimit.LiftLocal.Support
public import SigmaModel.Proofs.FieldLimit.LiftLocal.ArrayBounds

/-! FieldLiftLocal, L8004–L8012: integrate the copy telescope on the comparison history. -/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace SigmaModel.FieldLiftLocalAux

open FormCalc CostLiftOne

variable {n L J k : ℕ} [NeZero L] {φ : ℝ → ℝ} {T : ℕ → ℕ} [∀ i, NeZero (T i)]

local notation "X" => rectChain T T
local notation "g" => fun _ : ℕ => ordinaryGrid φ L
local notation "Hist" => TorusChain.LocHistory (rectChain T T) J n
local notation "Ω" => Config (Site (T 0) (T 0)) n

/-- The scalar difference at any intermediate level of the lift is continuous. -/
theorem delta_continuous (D : ℕ → LiftStepData n L) (hk : k ≤ J)
    (F : LiftLabel ((X).Grp k) n → Hist → ℝ) (hF : ∀ a, Continuous (F a))
    (hs : ∀ i < k, LiftSmoothKernel ((D i).kernel X i))
    {i : ℕ} (hi : i < k) (a : LiftLabel ((X).Grp i) n) :
    Continuous (delta D g k F i a) := by
  exact (lifted_continuous D hk F hF hs hi.le a).sub
    (lifted_continuous D hk F hF hs (by omega : i+1 ≤ k)
      (((X).per i).blockOf (g i) ((X).per (i+1)) a.1,a.2))

/-- Abstract the available Point copy estimate in absolute coordinates, so the
same estimate applies to each term in the telescope and the neighboring copy. -/
@[expose] def CopyBudget (b : ℕ → ℝ) (β p q C : ℝ) (B : ℕ → ℝ) (a : Site (T 0) (T 0)) (j : ℕ) :
    Prop :=
  ∀ i ≤ k, ∀ F : LiftLabel ((X).Grp i) n → Hist → ℝ,
    (∀ d, (X).IsLocFuture i (F d)) →
    (∀ d, MemLp (F d) (ENNReal.ofReal q) ((X).locHistoryLaw g b β J)) →
    (∀ h d y, F d h ≠ 0 → owner (φ := φ) (L := L) i y = d.1 →
      y ∈ square (a+(((10*L^i : ℕ) : ZMod (T 0)), ((10*L^i : ℕ) : ZMod (T 0))))
        (L^j-2*(10*L^i))) →
    eLpNorm (pointProjectionNorm β (square a (L^j)) (copyHat g b i F))
      (ENNReal.ofReal p) (torusLaw β (T 0) (T 0) n) ≤
      ENNReal.ofReal (C * (L : ℝ)^i * Real.sqrt (B i/β) *
        Bg.MixedNorm.squareNorm ((X).locHistoryLaw g b β J) q F)

/-- The finite sum of projected defects, with the common spatial gradient pulled out. -/
theorem copy_telescope_bound (hn : 3 ≤ n) (hL : 2 ≤ L) (hk : k ≤ J)
    (b Ag : ℕ → ℝ) (β p q Cp : ℝ) (hp : 2 < p) (hCp : 0 ≤ Cp)
    (B : ℕ → ℝ) (a : Site (T 0) (T 0)) (j : ℕ)
    (hc : (X).IsCompatible g J) (hr : ∀ i < J, (g i).IsRegular Ag ∧ 0 < b i)
    (hpoint : CopyBudget (φ := φ) (L := L) (n := n) (J := J) (k := k) b β p q Cp B a j)
    (D : ℕ → LiftStepData n L) (F : LiftLabel ((X).Grp k) n → Hist → ℝ)
    (hF : ∀ d, Continuous (F d)) (hFfuture : ∀ d, (X).IsLocFuture k (F d))
    (hs : ∀ i < k, LiftSmoothKernel ((D i).kernel X i))
    (ρ Cg : ℝ) (hρ : 0 < ρ) (hCg : 0 ≤ Cg)
    (hgrad : ∀ i < k,
      Bg.MixedNorm.squareNorm ((X).locHistoryLaw g b β J) q
        (fun x h => liftAtSite (fun d => delta D g k F i d h) x) ≤
      Cg * ρ^(k-i-1) * (L : ℝ)^(k-i) *
        Bg.MixedNorm.squareNorm ((X).locHistoryLaw g b β J) q
          (liftSpatialGrad ((X).per k).step (fun x h => liftAtSite (fun d => F d h) x)))
    (hsupp : ∀ i < k, ∀ h d y, delta D g k F i d h ≠ 0 →
      owner (φ := φ) (L := L) i y = d.1 →
      y ∈ square (a+(((10*L^i : ℕ) : ZMod (T 0)), ((10*L^i : ℕ) : ZMod (T 0))))
        (L^j-2*(10*L^i))) :
    let ν := (X).locHistoryLaw (n := n) g b β J
    let G := Bg.MixedNorm.squareNorm ν q
      (liftSpatialGrad ((X).per k).step (fun x h => liftAtSite (fun d => F d h) x))
    let C := Cp * Real.sqrt (Fintype.card (Bg.RotPlane n)) * Cg
    eLpNorm (pointProjectionNorm β (square a (L^j))
      ((X).pinHatOne D g b k (fun h d => F d h) - copyHat g b k F))
      (ENNReal.ofReal p) (torusLaw β (T 0) (T 0) n) ≤
      ENNReal.ofReal (∑ i : Fin k, C * (L : ℝ)^k * Real.sqrt (B i / β) *
        ρ^(k-i.val-1) * G) := by
  intro ν G C
  let : IsProbabilityMeasure ν := (LocHistoryMarginals.proof n hn g Ag b β J X hc hr).1
  have hFmem d : MemLp (F d) 2 ν := coeff_memLp _ (hF d) 2
  have hd i (hi : i < k) d := delta_continuous (φ := φ) D hk F hF hs hi d
  have hdmem i (hi : i < k) d : MemLp (delta D g k F i d) (ENNReal.ofReal q) ν :=
    coeff_memLp _ (hd i hi d) _
  have hM (i : Fin k) :
      0 ≤ C * (L : ℝ)^k * Real.sqrt (B i / β) * ρ^(k-i.val-1) * G := by
    dsimp [C,G]
    unfold Bg.MixedNorm.squareNorm
    positivity
  apply lift_copy_error hn β p (by linarith) g b Ag hc hr D k hk
    (fun _ _ => ordinaryGrid_isLawful φ (by omega)) F hFmem
    (fun i hi d => coeff_memLp _ (hd i hi d) 2) (fun i hi d => (hd i hi d).measurable)
    (square a (L^j)) _ (fun i => ⟨hM i,?_⟩)
  have h := hpoint i i.isLt.le (delta D g k F i)
    (delta_future D g hk F hFfuture hs i.isLt) (hdmem i i.isLt) (hsupp i i.isLt)
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have h₁ := CostCopied.squareNorm_labels ν q (fun h d => delta D g k F i d h)
    (hdmem i i.isLt)
  have h₂ := hgrad i i.isLt
  have he : (L : ℝ)^i.val * (L : ℝ)^(k-i.val) = (L : ℝ)^k := by
    rw [← pow_add, Nat.add_sub_of_le i.isLt.le]
  calc
    _ ≤ Cp * (L : ℝ)^i.val * Real.sqrt (B i / β) *
        (Real.sqrt (Fintype.card (Bg.RotPlane n)) *
          (Cg * ρ^(k-i.val-1) * (L : ℝ)^(k-i.val) * G)) := by
      gcongr
      exact h₁.trans (mul_le_mul_of_nonneg_left h₂ (Real.sqrt_nonneg _))
    _ = _ := by
      dsimp only [C]
      calc
        _ = Cp * Real.sqrt (Fintype.card (Bg.RotPlane n)) * Cg *
            ((L : ℝ)^i.val * (L : ℝ)^(k-i.val)) * Real.sqrt (B i / β) *
              ρ^(k-i.val-1) * G := by ac_rfl
        _ = _ := by rw [he]

end SigmaModel.FieldLiftLocalAux
