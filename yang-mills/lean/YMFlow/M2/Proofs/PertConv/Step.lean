module

public import YMFlow.M2.Proofs.PertConv.Graph2
import YMFlow.Lib.Misc.Misc18
import YMFlow.Lib.OneStep.OneStep02
import YMFlow.Lib.Taylor.Taylor05

/-!
# x.pertconv, helper: the recursion of one pair (08:354-372)

With `F_m = G_{m,h,l} - Ḡ_m`: `G'_{m,h,l} = J_m^*F_m + Ḡ'_m` (l.graphs (iii): linearity, then the lower forms
of the same weight do not enter), and (e.change) gives
`F_{m+1} = J_m^*F_m + F̃_m`, `F̃_m = Ḡ'_m - Σ_{i=1}^h a^{(h-i)}_{m,i} G_{m+1,h-i,l} - Ḡ_{m+1}`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.PertConv

open YMFlow

variable {N : ℕ} {ε : ℝ}

/-- Polynomials in `a_1, …, a_i` converge (x.jetform `PartCoup`, copied: `coupCoeff_poly`). -/
theorem coup_conv (q k i : ℕ) (hi : i ≤ q) (a : ℕ → ℕ → ℝ)
    (ha : ∀ j, 1 ≤ j → j ≤ i → ConvR fun m => a m j) : ConvR fun m => M2.coupCoeff q (a m) k i := by
  obtain ⟨p, hp⟩ := Lib.Taylor.coupCoeff_poly q k i hi
  simp_rw [hp]
  exact ConvR.eval p (fun j m => a m ((j : ℕ) + 1)) fun j => ha _ (by omega) (by omega)

namespace Setup

variable {K : Construction N ε} (S : Setup N ε K)

/-- `G'_{m,h,l} = J_m^*F_m + Ḡ'_m`. -/
theorem lin_identity {h l : ℕ} (hl : 2 ≤ l) (hw1 : 1 ≤ l + 2 * h - 2) (hq : l + 2 * h ≤ 2 * S.q + 3)
    (Gb : ℕ → (l : ℕ) → Form N l) (hGbs : ∀ m, (Gb m l).IsSymm)
    (hGbfin : ∀ m, ∃ ν, 0 < ν ∧ (Gb m l).wnorm ν ≠ ⊤) (m : ℕ) :
    GprimeZ K S.H S.q (Kseq K.params m) (actionForms (S.W m)) h l =
      formPullK (Jseq K.params m) (S.G m h l - Gb m l) +
        GprimeZ K S.H S.q (Kseq K.params m) (S.Gin h l Gb m) h l := by
  obtain ⟨η, νc, hη, hη1, hνc, hcl⟩ := kseq_class S.hKm
  obtain ⟨νb, hνb, hfin⟩ := hGbfin m
  set νm := min (min (S.c m / 2) νb) νc
  have hνm : 0 < νm := lt_min (lt_min (by linarith [S.c_pos m]) hνb) hνc
  set G1 : ℕ → (l : ℕ) → Form N l := fun h' l' => if h' = h ∧ l' = l then Gb m l' else S.G m h' l'
  have e1 : G1 h l = Gb m l := by simp [G1]
  have hlin := (S.hGC.2 η νm hη hη1 hνm S.H S.q (Kseq K.params m) (actionForms (S.W m)) G1 h l
    (Lib.Misc.inClass_mono (hcl m) le_rfl hη (min_le_right _ _)) (by omega) hl hw1 (S.G_symm m h l)
    (by rw [e1]; exact hGbs m)
    (ne_top_of_le_ne_top (S.G_fin m h l) (Lib.OneStep.wnorm_mono_Actions _ ((min_le_left _ _).trans (min_le_left _ _))))
    (by rw [e1]; exact ne_top_of_le_ne_top hfin (Lib.OneStep.wnorm_mono_Actions _ ((min_le_left _ _).trans
      (min_le_right _ _))))
    fun h' l' hne => by
      simp only [G1]
      rw [if_neg (by omega)]
      rfl).2
  rw [hlin, e1]
  congr 1
  refine (S.hGC.1 S.H S.q (Kseq K.params m) G1 (S.Gin h l Gb m) h l (by omega) hw1 ?_).symm
  intro h' l' _ _ _ hw
  simp only [Gin, G1]
  split_ifs <;> first | rfl | omega

/-- The remainder `F̃_m`. -/
def Ft (h l : ℕ) (Gb : ℕ → (l : ℕ) → Form N l) (m : ℕ) : Form N l :=
  GprimeZ K S.H S.q (Kseq K.params m) (S.Gin h l Gb m) h l -
    ∑ i ∈ Finset.range h, M2.coupCoeff S.q (S.a m) (h - (i + 1)) (i + 1) • S.G (m + 1) (h - (i + 1)) l -
    Gb (m + 1) l

/-- `F_{m+1} = J_m^*F_m + F̃_m`. -/
theorem rec_identity {h l : ℕ} (hl : 2 ≤ l) (hw1 : 1 ≤ l + 2 * h - 2) (hq : l + 2 * h ≤ 2 * S.q + 3)
    (Gb : ℕ → (l : ℕ) → Form N l) (hGbs : ∀ m, (Gb m l).IsSymm)
    (hGbfin : ∀ m, ∃ ν, 0 < ν ∧ (Gb m l).wnorm ν ≠ ⊤) (m : ℕ) :
    S.G (m + 1) h l - Gb (m + 1) l =
      formPullK (Jseq K.params m) (S.G m h l - Gb m l) + S.Ft h l Gb m := by
  have hj := S.jet m h l hl hq
  rw [S.lin_identity hl hw1 hq Gb hGbs hGbfin m, Finset.sum_range_succ', Nat.sub_zero,
    Lib.Taylor.coupCoeff_zero, one_smul] at hj
  unfold Ft
  have e : S.G (m + 1) h l = formPullK (Jseq K.params m) (S.G m h l - Gb m l) +
      GprimeZ K S.H S.q (Kseq K.params m) (S.Gin h l Gb m) h l -
      ∑ i ∈ Finset.range h, M2.coupCoeff S.q (S.a m) (h - (i + 1)) (i + 1) •
        S.G (m + 1) (h - (i + 1)) l := by
    rw [hj]
    unfold G
    abel
  rw [e]
  abel

end Setup

end YMFlow.M2.Proofs.PertConv
