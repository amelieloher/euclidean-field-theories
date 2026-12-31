module

public import YMFlow.M2.Proofs.ChangeVariables.Blocks
public import YMFlow.M2.Proofs.ChangeVariables.Tree
public import YMFlow.Lib.Taylor.Taylor18
public import YMFlow.Lib.Taylor.Taylor19
public import YMFlow.Lib.SUChart.SUChart03

/-!
# l.changevariables: the constant operators and the tree rows of `∇̃`

`I`, `I*`, the injection of internal functions, the extension `φ ↦ φ̄`, the restriction `ψ ↦ ψ(b·)` and
`B ↦ χ_B` are constant `t`-kernels (`cst`). On the links of `𝒯`, where `Ũ^{(t)}` is one, `∇̃` is the constant
`MT` (11:329): `cst P0 · ∇̃ = cst MT`. `MT` annihilates the extensions `φ̄` (they are constant on cells).
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.ChangeVariables

open YMFlow

variable {b N : ℕ}

/-- The matrix of the injection of internal functions. -/
@[expose] def Jint (b N : ℕ) : Matrix (FunIdx b N) (IntIdx b N) ℝ := fun c d => if c = d.1 then 1 else 0

/-- The matrix of the extension `φ ↦ φ̄`. -/
@[expose] def Ebar (b N : ℕ) : Matrix (FunIdx b N) (FunIdx 1 N) ℝ := fun c p => if c.2 = p.2 then 1 else 0

/-- The matrix of the restriction `ψ ↦ ψ(b·)`. -/
@[expose] def Rmat (b N : ℕ) : Matrix (FunIdx 1 N) (FunIdx b N) ℝ := fun p c =>
  if (∀ i, (c.1 i : ℕ) = 0) ∧ p.2 = c.2 then 1 else 0

/-- The matrix of `B ↦ χ_B`. -/
@[expose] def Chi (b N : ℕ) : Matrix (IntIdx b N) (CellIdx 1 N) ℝ := fun a a' =>
  if a.1.2 = a'.2.2 then ((a.1.1 a'.2.1 : ℕ) : ℝ) / b else 0

private theorem cst_entry {ι ι' : Type} {M : Matrix ι ι' ℝ} {O : TKernel ι ι'}
    (h : ∀ n y y' i j, O n y y' i j = if n = 0 ∧ y = y' then M i j else 0) : O = cst M := by
  funext n y y'; ext i j; rw [h]; simp only [cst]; split_ifs <;> rfl

theorem injI_eq : injI b N = cst (I0 b N) := cst_entry fun n y y' i j => by
  simp only [injI, I0]; split_ifs <;> simp_all

theorem injIstar_eq : injIstar b N = cst (I0 b N).transpose := by
  rw [injIstar, injI_eq, cst_adj]

theorem injInt_eq : injInt b N = cst (Jint b N) := cst_entry fun n y y' i j => by
  simp only [injInt, Jint]; split_ifs <;> simp_all

theorem barExt_eq : barExt b N = cst (Ebar b N) := cst_entry fun n y y' i j => by
  simp only [barExt, Ebar]; split_ifs <;> simp_all

theorem restrB_eq : restrB b N = cst (Rmat b N) := cst_entry fun n y y' i j => by
  simp only [restrB, Rmat]; split_ifs <;> simp_all

theorem chiMap_eq : chiMap b N = cst (Chi b N) := cst_entry fun n y y' i j => by
  simp only [chiMap, Chi]; split_ifs <;> simp_all

/-! ## Identities of the constant matrices -/

theorem Rmat_mul_Jint : Rmat b N * Jint b N = 0 := by
  ext p d
  simp only [Matrix.mul_apply, Jint, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, Matrix.zero_apply, Rmat]
  obtain ⟨i, hi⟩ := d.2
  rw [if_neg fun h => hi (h.1 i)]

theorem Rmat_mul_Ebar (hb : 0 < b) : Rmat b N * Ebar b N = 1 := by
  ext p q
  rw [Matrix.mul_apply, Fintype.sum_eq_single ((fun _ => ⟨0, hb⟩), p.2) fun c hc => by
    simp only [Rmat, Ebar]
    split_ifs with h1 h2 <;> simp
    exact hc (Prod.ext (funext fun i => Fin.ext (h1.1 i)) h1.2.symm)]
  have e : p.1 = q.1 := funext fun i => Subsingleton.elim _ _
  simp only [Rmat, Ebar, Matrix.one_apply]
  by_cases h : p.2 = q.2
  · have : p = q := Prod.ext e h
    simp [this]
  · have : p ≠ q := fun e' => h (congrArg Prod.snd e')
    simp [h, this]

theorem Jint_t_mul_Jint : (Jint b N).transpose * Jint b N = 1 := by
  ext d d'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Jint, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.one_apply]
  by_cases h : d = d'
  · subst h; simp
  · rw [if_neg fun e => h (Subtype.ext e), if_neg h]

/-- `MT` annihilates the extensions: `∇̃φ̄` vanishes on the tree links. -/
theorem MT_mul_Ebar : MT b N * Ebar b N = 0 := by
  ext a p
  simp only [Matrix.mul_apply, MT, Ebar, Matrix.zero_apply]
  by_cases h : inTree b (a.link 0)
  · obtain ⟨h1, -⟩ := (tree_iff a).1 h
    have hb : 0 < b := Fin.pos (a.1 0)
    let t : Dir → Fin b := fun l => ⟨(a.1 l : ℕ) + if l = a.2.1 then 1 else 0, by
      have := (a.1 l).isLt; split_ifs with hl
      · subst hl; omega
      · omega⟩
    have ht : IsTgt a t := fun _ => rfl
    have hne : t ≠ a.1 := fun e => by
      have := congrArg (fun r => (r a.2.1 : ℕ)) e
      simp [t] at this
    have hu : ∀ r, IsTgt a r ↔ r = t := fun r => ⟨fun h' => isTgt_unique h' ht, fun e => e ▸ ht⟩
    simp only [hu]
    rw [Fintype.sum_eq_add (t, a.2.2) (a.1, a.2.2) (fun e => hne (congrArg Prod.fst e)) fun c hc => by
      by_cases hα : a.2.2 = c.2
      · have e1 : c.1 ≠ t := fun e => hc.1 (Prod.ext e hα.symm)
        have e2 : a.1 ≠ c.1 := fun e => hc.2 (Prod.ext e.symm hα.symm)
        simp [e1, e2]
      · simp [hα]]
    simp only [h, true_and, if_true, Ne.symm hne, if_false, sub_zero, zero_sub]
    split_ifs <;> norm_num
  · simp [h]

/-- `Mi = MT · Jint`. -/
theorem MT_mul_Jint : MT b N * Jint b N = Mi b N := by
  ext a d
  simp only [Matrix.mul_apply, Jint, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, Mi]

/-! ## The tree rows of `∇̃` -/

private theorem cell_eq (hb : 0 < b) {y y' u u' : ℤ} (hu : 0 ≤ u) (hu' : u < b) (hv : 0 ≤ u')
    (hv' : u' < b) : (b : ℤ) * y + u = b * y' + u' ↔ y = y' ∧ u = u' := by
  constructor
  · intro h
    have e : u = u' := by
      have := congrArg (· % (b : ℤ)) h
      simp only [Int.mul_add_emod_self_left] at this
      rwa [Int.emod_eq_of_lt hu hu', Int.emod_eq_of_lt hv hv'] at this
    subst e
    exact ⟨mul_left_cancel₀ (by exact_mod_cast hb.ne' : (b : ℤ) ≠ 0) (by linarith : (b : ℤ) * y = b * y'), rfl⟩
  · rintro ⟨rfl, rfl⟩; rfl

private theorem src_iff (a : CellIdx b N) (c : FunIdx b N) (y y' : Pt ℤ) :
    (a.link y).1 = c.pt y' ↔ y = y' ∧ a.1 = c.1 := by
  have hb : 0 < b := Fin.pos (a.1 0)
  have key : ∀ l, (b : ℤ) * y l + ((a.1 l : ℕ) : ℤ) = b * y' l + ((c.1 l : ℕ) : ℤ) ↔
      y l = y' l ∧ (a.1 l : ℕ) = (c.1 l : ℕ) := fun l => by
    rw [cell_eq hb (by positivity) (by exact_mod_cast (a.1 l).isLt) (by positivity)
      (by exact_mod_cast (c.1 l).isLt)]
    exact and_congr_right fun _ => Nat.cast_inj
  simp only [CellIdx.link, FunIdx.pt, funext_iff, key, Fin.val_inj]
  exact forall_and

private theorem tgt_iff (a : CellIdx b N) (h : inTree b (a.link 0)) (c : FunIdx b N) (y y' : Pt ℤ) :
    (a.link y).tgt = c.pt y' ↔ y = y' ∧ IsTgt a c.1 := by
  have hb : 0 < b := Fin.pos (a.1 0)
  obtain ⟨h1, -⟩ := (tree_iff a).1 h
  have key : ∀ l, (b : ℤ) * y l + ((a.1 l : ℕ) : ℤ) + (if l = a.2.1 then 1 else 0) =
      b * y' l + ((c.1 l : ℕ) : ℤ) ↔
      y l = y' l ∧ (c.1 l : ℕ) = (a.1 l : ℕ) + if l = a.2.1 then 1 else 0 := fun l => by
    have hlt : ((a.1 l : ℕ) : ℤ) + (if l = a.2.1 then 1 else 0) < b := by
      have := (a.1 l).isLt
      split_ifs with hl
      · subst hl; omega
      · omega
    rw [add_assoc, cell_eq hb (by split_ifs <;> positivity) hlt (by positivity)
      (by exact_mod_cast (c.1 l).isLt)]
    refine and_congr_right fun _ => ?_
    split_ifs <;> omega
  simp only [Link.tgt, unit, CellIdx.link, FunIdx.pt, funext_iff, Pi.add_apply, Pi.single_apply, key, IsTgt]
  exact forall_and

private theorem taylorCoeff_const (k : ℝ) (n : Fin 3) :
    taylorCoeff n (fun _ => k) = if n = 0 then k else 0 := by
  unfold taylorCoeff
  rw [iteratedDeriv_const]
  fin_cases n <;> simp

/-- **The tree rows of `∇̃`**: on a link of `𝒯`, `∇̃` is the constant `MT` (11:329). -/
theorem gradTilde_tree (X : Lie N) {a : CellIdx b N} (h : inTree b (a.link 0)) (n : Fin 3)
    (y y' : Pt ℤ) (c : FunIdx b N) :
    gradTilde b X n y y' a c = if n = 0 ∧ y = y' then MT b N a c else 0 := by
  have hb : 0 < b := Fin.pos (a.1 0)
  have hy : inTree b (a.link y) := by
    simpa only [inTree, CellIdx.link, Int.mul_add_emod_self_left, Pi.zero_apply, mul_zero, zero_add]
      using h
  have hf : (fun t => inner ℝ (lieBasis N a.2.2)
      (covGradZ (magTilde b X t) (Pi.single (c.pt y') (lieBasis N c.2)) (a.link y))) =
      fun _ => inner ℝ (lieBasis N a.2.2)
        ((Pi.single (c.pt y') (lieBasis N c.2) : Pt ℤ → Lie N) (a.link y).tgt -
          (Pi.single (c.pt y') (lieBasis N c.2) : Pt ℤ → Lie N) (a.link y).1) :=
    funext fun t => by
      simp only [covGradZ, YMFlow.Lib.Taylor.magTilde_tree b hb X t _ hy, YMFlow.Lib.SUChart.adSU_one]
  change taylorCoeff n _ = _
  rw [hf, taylorCoeff_const]
  simp only [inner_sub_right, Pi.single_apply, tgt_iff a h, src_iff]
  simp only [MT, h, true_and]
  by_cases hn : n = 0
  · by_cases hyy : y = y'
    · subst hyy
      simp only [hn, true_and, if_true]
      by_cases hα : a.2.2 = c.2
      · rw [if_pos hα]
        split_ifs <;> simp [hα]
      · rw [if_neg hα]
        split_ifs <;> simp [hα]
    · simp [hyy]
  · simp [hn]

/-- `P0 · ∇̃ = MT`, as `t`-kernels. -/
theorem P0_mul_gradTilde (X : Lie N) : (cst (P0 b N)).mul (gradTilde b X) = cst (MT b N) := by
  rw [cst_mul]
  funext n y y'
  ext a c
  simp only [P0, Matrix.diagonal_mul, cst]
  by_cases h : inTree b (a.link 0)
  · rw [if_pos h, one_mul, gradTilde_tree X h]
    split_ifs <;> rfl
  · rw [if_neg h, zero_mul]
    split_ifs <;> simp [MT, h]

end YMFlow.M2.Proofs.ChangeVariables
