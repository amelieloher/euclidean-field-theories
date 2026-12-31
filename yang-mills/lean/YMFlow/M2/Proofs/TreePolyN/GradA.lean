module

public import YMFlow.M2.Proofs.TreePolyN.Kernel
public import YMFlow.M1.Defs.Forms
import YMFlow.Lib.OneStep.OneStep02
public import YMFlow.Lib.Taylor.Taylor03
import YMFlow.Lib.Taylor.Taylor11
import YMFlow.Lib.Taylor.Taylor23

/-!
# TreePolyN: the forms of `(P∘𝒲)_0` vanish on gradients (12:87)

`(P∘𝒲)_0(A) = P(𝒲_0 A)`, `𝒲_0` is linear and kills gradients (`φ_{∇ψ} = ψ - ψ(0)`), so
`A ↦ (P∘𝒲)_0(A)` is invariant under `A ↦ A + t∇ψ`; through the formula of the Taylor kernels as a
mixed derivative (`tk_multi`) the forms vanish on gradients.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.TreePolyN

open YMFlow Finset

variable {N : ℕ}

/-! ## `𝒲_0` kills gradients -/

private theorem segPos_grad {M : Type} [AddCommGroup M] (φ : Pt ℤ → M) (p : Pt ℤ) (i : Dir) :
    ∀ k : ℕ, Multiplicative.toAdd (segPos (fun e => Multiplicative.ofAdd (grad φ e)) p i k) =
      φ (p + ((k : ℕ) : ℤ) • unit i) - φ p
  | 0 => by simp [segPos]
  | k + 1 => by
    rw [segPos, toAdd_mul, toAdd_ofAdd, segPos_grad φ p i k]
    simp only [grad, Link.tgt]
    have h : p + ((k : ℕ) : ℤ) • unit i + unit i = p + (((k + 1 : ℕ)) : ℤ) • unit i := by
      push_cast
      rw [add_smul, one_smul, add_assoc]
    rw [h]
    abel

private theorem segNeg_grad {M : Type} [AddCommGroup M] (φ : Pt ℤ → M) (p : Pt ℤ) (i : Dir) :
    ∀ k : ℕ, Multiplicative.toAdd (segNeg (fun e => Multiplicative.ofAdd (grad φ e)) p i k) =
      φ (p - ((k : ℕ) : ℤ) • unit i) - φ p
  | 0 => by simp [segNeg]
  | k + 1 => by
    rw [segNeg, toAdd_mul, toAdd_inv, toAdd_ofAdd, segNeg_grad φ p i k]
    simp only [grad, Link.tgt]
    have h : p - (((k + 1 : ℕ)) : ℤ) • unit i + unit i = p - ((k : ℕ) : ℤ) • unit i := by
      push_cast
      rw [add_smul, one_smul]
      abel
    rw [h]
    abel

private theorem segProd_grad {M : Type} [AddCommGroup M] (φ : Pt ℤ → M) (p : Pt ℤ) (i : Dir)
    (t : ℤ) : Multiplicative.toAdd (segProd (fun e => Multiplicative.ofAdd (grad φ e)) p i t) =
      φ (p + t • unit i) - φ p := by
  unfold segProd
  split_ifs with h
  · rw [segPos_grad, Int.toNat_of_nonneg h]
  · rw [segNeg_grad, Int.toNat_of_nonneg (by omega), neg_smul, sub_neg_eq_add]

theorem phiA_grad (φ : Pt ℤ → Lie N) (x : Pt ℤ) : phiA (grad φ) x = φ x - φ 0 := by
  unfold phiA pathProd
  simp only [toAdd_mul, segProd_grad]
  have e0 : pathPt (0 : Pt ℤ) x 0 = 0 := by funext j; simp [pathPt]
  have p0 : pathPt (0 : Pt ℤ) x 0 + x 0 • unit 0 = pathPt 0 x 1 := by
    funext j; fin_cases j <;> simp [pathPt, unit]
  have p1 : pathPt (0 : Pt ℤ) x 1 + x 1 • unit 1 = pathPt 0 x 2 := by
    funext j; fin_cases j <;> simp [pathPt, Fin.sum_univ_four, unit]
  have p2 : pathPt (0 : Pt ℤ) x 2 + x 2 • unit 2 = pathPt 0 x 3 := by
    funext j; fin_cases j <;> simp [pathPt, Fin.sum_univ_four, unit]
  have p3 : pathPt (0 : Pt ℤ) x 3 + x 3 • unit 3 = x := by
    funext j; fin_cases j <;> simp [pathPt, Fin.sum_univ_four, unit]
  rw [p0, p1, p2, p3, e0]
  abel

theorem W0_grad (φ : Pt ℤ → Lie N) : W0 (grad φ) = 0 := by
  rw [W0_eq]
  funext e
  simp only [Pi.sub_apply, Pi.zero_apply, grad, phiA_grad]
  abel

private theorem loop_lin (A B : Field ℤ (Lie N)) (t : ℝ) :
    ∀ L : List (Link ℤ × Bool), (L.map fun a => Lib.OneStep.sgn a.2 • (A a.1 + t • B a.1)).sum =
      (L.map fun a => Lib.OneStep.sgn a.2 • A a.1).sum + t • (L.map fun a => Lib.OneStep.sgn a.2 • B a.1).sum
  | [] => by simp
  | a :: L => by
    rw [List.map_cons, List.sum_cons, loop_lin A B t L, List.map_cons, List.sum_cons, List.map_cons,
      List.sum_cons, smul_add, smul_add, smul_comm (Lib.OneStep.sgn a.2) t]
    abel

theorem W0_lin (A B : Field ℤ (Lie N)) (t : ℝ) : W0 (A + t • B) = W0 A + t • W0 B := by
  funext e
  obtain ⟨z, i⟩ := e
  simp only [Pi.add_apply, Pi.smul_apply, Lib.OneStep.W0_eq_loop]
  exact loop_lin A B t _

theorem compW_zero_eq (P : ZPoly N) (A : Field ℤ (Lie N)) : compW P 0 A = P.eval (W0 A) := by
  unfold compW taylorCoeff
  have : Wfill 0 A = W0 A := by funext e; simp [Wfill]
  simp [this]

theorem compW_zero_grad (P : ZPoly N) (A : Field ℤ (Lie N)) (t : ℝ) (φ : Pt ℤ → Lie N) :
    compW P 0 (A + t • grad φ) = compW P 0 A := by
  rw [compW_zero_eq, compW_zero_eq, W0_lin, W0_grad, smul_zero, add_zero]

/-! ## Forms of kernels on finitely supported fields -/

theorem evalFin_toForm {l : ℕ} (K : CKern (Link ℤ) N l) (B : Fin l → (Link ℤ →₀ Lie N))
    (Z : Finset (Lib.Taylor.Slot N)) (hZ : ∀ i, ∀ e ∈ (B i).support, ∀ α, (e, α) ∈ Z) :
    (CKern.toForm K).evalFin B =
      ∑ s ∈ Fintype.piFinset (fun _ : Fin l => Z), K s * ∏ i, Lib.Taylor.coord (⇑(B i)) (s i) := by
  classical
  unfold Form.evalFin
  simp only [Lib.Taylor.toForm_apply]
  refine Eq.trans (Finset.sum_product (s := Fintype.piFinset fun i => (B i).support)
    (t := (univ : Finset (Fin l → LieIdx N))) (f := fun p => K (fun i => (p.1 i, p.2 i)) *
      ∏ i, inner ℝ (lieBasis N (p.2 i)) (B i (p.1 i)))).symm ?_
  have hsub : Fintype.piFinset (fun i => (B i).support ×ˢ (univ : Finset (LieIdx N))) ⊆
      Fintype.piFinset (fun _ : Fin l => Z) := by
    intro s hs
    simp only [Fintype.mem_piFinset, mem_product] at hs ⊢
    exact fun i => hZ i _ (hs i).1 _
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_nbij' (fun p i => (p.1 i, p.2 i)) (fun s => (fun i => (s i).1, fun i => (s i).2))
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [mem_product, Fintype.mem_piFinset] at hp ⊢
      exact fun i => ⟨hp.1 i, mem_univ _⟩
    · intro s hs
      simp only [mem_product, Fintype.mem_piFinset] at hs ⊢
      exact ⟨fun i => (hs i).1, mem_univ _⟩
    · intro p _
      rfl
    · intro s _
      rfl
    · intro p _
      rfl
  · intro s _ hs
    simp only [Fintype.mem_piFinset, mem_product, not_forall] at hs
    obtain ⟨i, hi⟩ := hs
    have h1 : (s i).1 ∉ (B i).support := fun h => hi ⟨h, mem_univ _⟩
    rw [Finsupp.notMem_support_iff] at h1
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (mem_univ i) ?_)
    simp [Lib.Taylor.coord, h1]

/-- **(i), gradients**: the forms of `(P∘𝒲)_0` vanish on gradients. -/
theorem compWPoly_zero_vanish {P : ZPoly N} {d : ℕ} (hd : P.DegLE d) (hG : Growth P) (l : ℕ) :
    (CKern.toForm (compWPoly P 0 l)).VanishesOnGrad := by
  classical
  intro A i φ
  set B := Function.update A i (gradFin φ) with hBd
  set Z : Finset (Lib.Taylor.Slot N) := (univ.biUnion fun j => (B j).support) ×ˢ univ with hZd
  have hZ : ∀ j, ∀ e ∈ (B j).support, ∀ α, (e, α) ∈ Z := fun j e he α => by
    rw [hZd, mem_product, mem_biUnion]
    exact ⟨⟨j, mem_univ _, he⟩, mem_univ _⟩
  rw [evalFin_toForm _ B Z hZ]
  have hRep := compW_polyRep hd hG 0
  set Bf : Fin l → Field ℤ (Lie N) := fun j => ⇑(B j) with hBf
  set Bz : Fin l → Field ℤ (Lie N) := Function.update Bf i 0 with hBz
  have hf : ∀ j, ∀ x ∉ Z, Lib.Taylor.coord (Bf j) x = 0 := fun j x hx => by
    have : B j x.1 = 0 := by
      by_contra h
      exact hx (hZ j x.1 (Finsupp.mem_support_iff.2 h) x.2)
    simp [Lib.Taylor.coord, hBf, this]
  have hz : ∀ j, ∀ x ∉ Z, Lib.Taylor.coord (Bz j) x = 0 := fun j x hx => by
    by_cases h : j = i
    · subst h
      simp [hBz, Lib.Taylor.coord_zero]
    · simp only [hBz, Function.update_of_ne h]
      exact hf j x hx
  have hgi : Bf i = grad ⇑φ := by
    funext e
    simp [hBf, hBd, gradFin_apply]
  have hF : (fun t : Fin l → ℝ => compW P 0 (∑ j, t j • Bf j)) =
      fun t => compW P 0 (∑ j, t j • Bz j) := by
    funext t
    have hj : ∀ j, t j • Bf j = t j • Bz j + if j = i then t i • grad ⇑φ else 0 := fun j => by
      by_cases h : j = i
      · subst h
        simp [hBz, hgi]
      · simp [hBz, h]
    rw [Finset.sum_congr rfl fun j _ => hj j, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [mem_univ, if_true]
    exact compW_zero_grad P _ _ _
  change ∑ s ∈ _, taylorKernelZ (compW P 0) l s * ∏ j, Lib.Taylor.coord (Bf j) (s j) = 0
  rw [tk_multi hRep Bf Z hf, hF, ← tk_multi hRep Bz Z hz]
  refine Finset.sum_eq_zero fun s _ => mul_eq_zero_of_right _ (Finset.prod_eq_zero (mem_univ i) ?_)
  simp [hBz, Lib.Taylor.coord_zero]

end YMFlow.M2.Proofs.TreePolyN
