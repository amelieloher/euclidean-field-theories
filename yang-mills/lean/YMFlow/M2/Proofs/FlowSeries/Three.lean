module

public import YMFlow.M2.Proofs.FlowSeries.Setup
public import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Part (iii) of l.flowseries (helper)

At a level `m`: p.perturbative (iii) gives a block average `P` of `W_m` with the reproduced coefficients;
l.output says `P = seriesForms` (its kernel is `K_m`), x.jetform turns the reproduced coefficients into `jetComb`;
at the weight `j = l + 2h - 2` the two sides are those of (e.change). `G'_{h,1} = 0` is l.output (i).
At `m = ∞`: the limit of (e.change) at `(es, Xs)` — the left side by l.graphs (ii) (weight `≥ 1`) or by
`K_m' = K_{m+1} → K_∞ = K_∞'` (weight `0`), the right side by x.jetform `PartCoup` and `IsLimitActions`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.FlowSeries

open YMFlow Filter Topology
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {q : ℕ}

theorem sdb_W (Fd : PertFlow K q) (m : ℕ) : ∃ C : ℝ, SecondDerivBounds (Fd.W m 0).toLocalTerms C :=
  let ⟨C, hC⟩ := Fd.isFlow.2.2.2.2.2.1
  ⟨C, hC m⟩

/-- (e.change) at a level `m`. -/
theorem jetChange_m (hO : Output.Stmt N ε K) (hJ : JetForm.Stmt N) (Fd : PertFlow K q) (H : HaarChart N)
    (m : ℕ) : M2.IsJetChange K H q (Kseq K.params m) (actionForms (Fd.W m)) (Fd.a m)
      (actionForms (Fd.W (m + 1))) := by
  obtain ⟨P, hP, hPeq⟩ := Fd.isFlow.2.2.2.2.1 m
  have hser := (hO.1 q Fd.c Fd.Cj (Fd.W m) (sdb_W Fd m) H).2.2 P hP
  rw [kernel_W0] at hser
  intro h l hl hlj
  have key : M2.seriesForms K H q (Kseq K.params m) (actionForms (Fd.W m)) (l + 2 * h - 2) l =
      M2.jetComb q (Fd.a m) (actionForms (Fd.W (m + 1))) (l + 2 * h - 2) l := by
    funext es
    ext Xs
    rw [← hser, hPeq _ (by omega), hJ.1]
  have e : (l + 2 * h - 2 + 2 - l) / 2 = h := by omega
  unfold M2.seriesForms M2.jetComb at key
  rw [if_pos (by omega), if_pos (by omega), e] at key
  exact key

theorem gprime_one_m (hO : Output.Stmt N ε K) (Fd : PertFlow K q) (H : HaarChart N) (m h : ℕ) :
    GprimeZ K H q (Kseq K.params m) (actionForms (Fd.W m)) h 1 = 0 := by
  have := (hO.2.1 q Fd.c Fd.Cj (Fd.W m) (sdb_W Fd m) H).2 h
  rwa [kernel_W0] at this

/-! ## The limit of the left side -/

theorem toForm_prime_tendsto (Kp : ℕ → Kern) (Kq : Kern) (hK : ∀ e e', Tendsto (fun m => Kp m e e') atTop
    (𝓝 (Kq e e'))) (es : Fin 2 → Link ℤ) (Xs : Fin 2 → Lie N) :
    Tendsto (fun m => CKern.toForm (primeCoord (N := N) (Kp m) 2) es Xs) atTop
      (𝓝 (CKern.toForm (primeCoord (N := N) Kq 2) es Xs)) := by
  unfold CKern.toForm
  simp only [sum_apply, smul_apply, smul_eq_mul]
  refine tendsto_finsetSum _ fun α _ => Tendsto.mul_const _ ?_
  simp only [primeCoord]
  exact (hK _ _).mul_const _

theorem gprimeZ_zero_two (H : HaarChart N) (Kq : Kern) (G : ℕ → (l : ℕ) → Form N l) :
    GprimeZ K H q Kq G 0 2 = CKern.toForm (primeCoord (Kq.prime K.params) 2) := by
  unfold GprimeZ
  rw [if_neg (by norm_num), if_pos ⟨rfl, le_rfl⟩]

theorem form_sum_apply {l : ℕ} (s : Finset ℕ) (c : ℕ → ℝ) (F : ℕ → Form N l) (es : Fin l → Link ℤ)
    (Xs : Fin l → Lie N) : (∑ i ∈ s, c i • F i) es Xs = ∑ i ∈ s, c i * F i es Xs := by
  simp [Finset.sum_apply]

/-- The rate of `IsLimitActions` summed over the degrees up to `D`. -/
theorem limit_rates {Fd : PertFlow K q} {Winf : Fin (q + 1) → LocalAction N Fd.c Fd.Cj} {ainf : ℕ → ℝ}
    (hlim : IsLimitActions Fd.a Fd.W Winf ainf) (D : ℕ) :
    ∃ c' νl Cr : ℝ, 0 < c' ∧ 0 < νl ∧
      (∀ m h, 1 ≤ h → h ≤ q → |Fd.a m h - ainf h| ≤ Cr * Real.exp (-(c' * m))) ∧
      ∀ l (hl : 1 ≤ l), l ≤ D → ∀ m (h : Fin (q + 1)),
        Form.wnorm νl (coverForm (Fd.W m h).a l hl - coverForm (Winf h).a l hl) ≤
          ENNReal.ofReal (Cr * Real.exp (-(c' * m))) := by
  obtain ⟨c', νl, hc', hνl, ⟨Ca, hCa⟩, hW⟩ := hlim
  choose Cl hCl using hW
  set Cr := |Ca| + ∑ l ∈ Finset.range (D + 1), (if hl : 1 ≤ l then |Cl l hl| else 0)
  have hsum0 : 0 ≤ ∑ l ∈ Finset.range (D + 1), (if hl : 1 ≤ l then |Cl l hl| else 0) :=
    Finset.sum_nonneg fun l _ => by split_ifs <;> positivity
  refine ⟨c', νl, Cr, hc', hνl, fun m h h1 h2 => ?_, fun l hl hlD m h => ?_⟩
  · refine (hCa m h h1 h2).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    linarith [le_abs_self Ca]
  · refine (hCl l hl m h).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le))
    have h1 : |Cl l hl| ≤ ∑ l ∈ Finset.range (D + 1), (if hl : 1 ≤ l then |Cl l hl| else 0) := by
      have := Finset.single_le_sum (f := fun l => if hl : 1 ≤ l then |Cl l hl| else 0)
        (fun l _ => by split_ifs <;> positivity) (Finset.mem_range.2 (Nat.lt_succ_of_le hlD))
      simpa [dif_pos hl] using this
    linarith [le_abs_self (Cl l hl), abs_nonneg Ca]

end YMFlow.M2.Proofs.FlowSeries
