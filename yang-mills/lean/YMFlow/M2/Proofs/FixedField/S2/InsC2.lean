module

public import YMFlow.M2.Proofs.FixedField.S2.InsC1
public import YMFlow.Lib.Taylor.PG1

/-!
# l.fixedfield, helper: `ins(𝒞)·𝒞⁻¹ = 1` as `t`-kernels

`insC` is the `t`-kernel of the insertions of `A^{(1)}` into `𝒞(e^B)` on the free cell coordinates. With l.criticalfield
(iii) (`ins(𝒞⁻¹) = CinvOp`) and `ins_cinv_sum`, the entries of `insC · CinvOp` (`TKernel.mul`, `KernelM.comp`) are the
sums of x.taylorrules (c) read through the bijection `FreeIx` (`insC_mul_cinv`).
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter Set

namespace YMFlow.M2.Proofs.FixedField.S2

open YMFlow

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- The insertions of `A^{(1)}` into `𝒞(e^B)`, as a `t`-kernel on the free cell coordinates. -/
def insC {K : Construction N ε} (FI : FreeIx K.b N)
    (Cst : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ) (X : Lie N) :
    TKernel (FreeIdx K.b N) (FreeIdx K.b N) := fun n y y' a a' =>
  taylorInsert (coarseChart (fun V => Cst V (FI.e (y, a)) (FI.e (y', a'))) 1) (magA1 X) n

theorem mul_entry {ι ι' ι'' : Type} [Fintype ι'] (O : TKernel ι ι') (O' : TKernel ι' ι'') (n : Fin 3)
    (y y'' : Pt ℤ) (i : ι) (k : ι'')
    (hs : ∀ a b : Fin 3, (a : ℕ) + b = n → ∀ (i : ι) (j : ι') (k : ι''),
      Summable fun y' => O a y y' i j * O' b y' y'' j k) :
    O.mul O' n y y'' i k = ∑ a : Fin 3, ∑ b : Fin 3,
      if (a : ℕ) + b = n then ∑' y', ∑ j, O a y y' i j * O' b y' y'' j k else 0 := by
  unfold TKernel.mul KernelM.comp
  simp only [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs with hab
  · have hm : Summable fun y' => O a y y' * O' b y' y'' := by
      refine Pi.summable.2 fun i' => Pi.summable.2 fun k' => ?_
      simp only [Matrix.mul_apply]
      exact summable_sum fun j _ => hs a b hab i' j k'
    have h1 := Pi.hasSum.1 (Pi.hasSum.1 hm.hasSum i) k
    rw [← h1.tsum_eq]
    simp only [Matrix.mul_apply]
  · rfl

/-- **`ins(𝒞)·𝒞⁻¹ = 1`.** -/
theorem insC_mul_cinv {K : Construction N ε} {W0 : LocalAction N c Cj} {r r' : ℝ} (hr' : 0 < r')
    (hTC : TaylorRules.PartC N) (FI : FreeIx K.b N)
    (hBZ : ∀ n : ℕ, ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ CritCoeff.BoundZ K W0 r r' n c₁ C₁)
    {Ustar : Field ℤ (SU N) → Field ℤ (SU N)} {Cst Lst : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
    (hfam : IsCritFamZ K W0 r r' Ustar Cst Lst) (X : Lie N) (hX : ‖X‖ = 1)
    (hIII : ∀ (p p' : FreeLinkZ K.b N) (y y' : Pt ℤ) (a a' : FreeIdx K.b N),
      p.1 = (a.1.link y, a.1.2.2) → p'.1 = (a'.1.link y', a'.1.2.2) → ∀ n : Fin 3,
        taylorInsert (coarseChart (fun V => critHessZ K W0 V (Ustar V) p p') 1) (magA1 X) n =
          CinvOp K W0 X n y y' a a') :
    (insC FI Cst X).mul (CinvOp K W0 X) = TKernel.one := by
  have hC : ∀ (b : Fin 3) (y' y'' : Pt ℤ) (j k : FreeIdx K.b N), CinvOp K W0 X b y' y'' j k =
      taylorInsert (coarseChart (fun V => critHessZ K W0 V (Ustar V) (FI.e (y', j)) (FI.e (y'', k))) 1)
        (magA1 X) b := fun b y' y'' j k => (hIII _ _ y' y'' j k (FI.link _ _) (FI.link _ _) b).symm
  -- the terms of x.taylorrules (c)
  set t : FreeLinkZ K.b N → FreeLinkZ K.b N → ℕ → ℕ → FreeLinkZ K.b N → ℝ := fun p p'' n k J =>
    taylorInsert (coarseChart (fun V => Cst V p J) 1) (magA1 X) k *
      taylorInsert (coarseChart (fun V => critHessZ K W0 V (Ustar V) J p'') 1) (magA1 X) (n - k) with ht
  have hst : ∀ p p'' n, ∀ k ≤ n, Summable (t p p'' n k) := by
    intro p p'' n k hk
    obtain ⟨hsum, -⟩ := ins_cinv_sum hr' hTC FI hBZ hfam X hX p p'' n
    refine Summable.of_norm_bounded hsum fun J => ?_
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun k => |t p p'' n k J|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  have hste : ∀ p p'' n, ∀ k ≤ n, Summable fun x : Pt ℤ × FreeIdx K.b N => t p p'' n k (FI.e x) :=
    fun p p'' n k hk => (FI.e.summable_iff (f := t p p'' n k)).2 (hst p p'' n k hk)
  have hsty : ∀ p p'' n, ∀ k ≤ n, ∀ j : FreeIdx K.b N, Summable fun y' => t p p'' n k (FI.e (y', j)) :=
    fun p p'' n k hk j => (hste p p'' n k hk).comp_injective fun y₁ y₂ h => (Prod.mk.inj h).1
  funext n y y''
  ext α α''
  rw [mul_entry]
  swap
  · intro a b hab i j k
    have := hsty (FI.e (y, i)) (FI.e (y'', k)) n a (by omega) j
    refine this.congr fun y' => ?_
    simp only [ht, insC, hC]
    congr 2
    omega
  let S : ℕ → ℕ → ℝ := fun i l => ∑' y', ∑ j : FreeIdx K.b N,
    taylorInsert (coarseChart (fun V => Cst V (FI.e (y, α)) (FI.e (y', j))) 1) (magA1 X) i *
    taylorInsert (coarseChart (fun V => critHessZ K W0 V (Ustar V) (FI.e (y', j)) (FI.e (y'', α''))) 1)
      (magA1 X) l
  have hS : ∀ a b : Fin 3, (if (a : ℕ) + b = n then ∑' y', ∑ j, insC FI Cst X a y y' α j *
      CinvOp K W0 X b y' y'' j α'' else 0) = if (a : ℕ) + b = n then S a b else 0 := by
    intro a b
    simp only [insC, hC, S]
  refine (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hS a b).trans ?_
  refine (Lib.Taylor.sum_fin3 S n).symm.trans ?_
  simp only [S]
  obtain ⟨-, hval⟩ := ins_cinv_sum hr' hTC FI hBZ hfam X hX (FI.e (y, α)) (FI.e (y'', α'')) n
  have hk : ∀ k ∈ Finset.range ((n : ℕ) + 1), (∑' y', ∑ j : FreeIdx K.b N,
      taylorInsert (coarseChart (fun V => Cst V (FI.e (y, α)) (FI.e (y', j))) 1) (magA1 X) k *
      taylorInsert (coarseChart (fun V => critHessZ K W0 V (Ustar V) (FI.e (y', j)) (FI.e (y'', α''))) 1)
        (magA1 X) ((n : ℕ) - k)) = ∑' x : Pt ℤ × FreeIdx K.b N, t (FI.e (y, α)) (FI.e (y'', α'')) n k (FI.e x) := by
    intro k hk
    have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    rw [(hste _ _ n k hk').tsum_prod' fun y' => (hasSum_fintype _).summable]
    simp only [tsum_fintype, ht]
  rw [Finset.sum_congr rfl hk, ← Summable.tsum_finsetSum fun k hk =>
    hste _ _ n k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]
  rw [FI.e.tsum_eq (fun J => ∑ k ∈ Finset.range ((n : ℕ) + 1), t (FI.e (y, α)) (FI.e (y'', α'')) n k J)]
  simp only [ht]
  rw [hval]
  simp only [TKernel.one, FI.e.injective.eq_iff, Prod.mk.injEq]
  by_cases hn : n = 0
  · subst hn
    by_cases hy : y = y''
    · subst hy
      simp [Matrix.one_apply]
    · simp [hy]
  · have : (n : ℕ) ≠ 0 := fun h => hn (Fin.ext h)
    simp [hn, this]

end YMFlow.M2.Proofs.FixedField.S2
