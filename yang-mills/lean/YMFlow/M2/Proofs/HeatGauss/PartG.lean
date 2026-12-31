module

public import YMFlow.M2.Proofs.HeatGauss.Deriv
import YMFlow.Lib.Resolvent.Resolvent03
public import YMFlow.Lib.Taylor.Taylor23
import YMFlow.Lib.Taylor.Taylor24

/-!
# x.heatgauss, `PartG`: the forms `G'_{h,l}` as mixed derivatives of `P_j`

`P_j(B) = Σ_d G'_{h,d}[B^d]/d!` (`PartP` and the definition of `heatP`), each term a homogeneous form of degree `d`.
The mixed derivative at `0` of `t ↦ P_j(Σ_i t_i B_i)` keeps only `d = l`, and gives `G'_{h,l}[B_1,…,B_l]` by the
symmetry of `heatOut` (x.heatrec `Symm`). For `j = 0`, `P_0 = ½⟨B,K'B⟩ = K'[B^2]/2!` with `K'` symmetric.
-/

public section

noncomputable section

open Finset

namespace YMFlow.M2.Proofs.HeatGauss

open YMFlow YMFlow.M2

section Generic

variable {N : ℕ} {Co : Type} [Fintype Co] {l : ℕ}

theorem iteratedFDeriv_sum_formE (S : Finset ℕ) (a : ℕ → ℝ) (F : (d : ℕ) → CKern Co N d)
    (Bs : Fin l → Co → Lie N) (hF : l ∈ S → ∀ (σ : Equiv.Perm (Fin l)) s, F l (s ∘ σ) = F l s) :
    iteratedFDeriv ℝ l (fun t : Fin l → ℝ => ∑ d ∈ S, a d * Lib.Taylor.formE (F d) (∑ i, t i • Bs i)) 0
        (fun i => Pi.single i 1) =
      if l ∈ S then a l * (l.factorial : ℝ) * ∑ c : Fin l → Co, ∑ α : Fin l → LieIdx N,
        F l (fun i => (c i, α i)) * ∏ i, inner ℝ (lieBasis N (α i)) (Bs i (c i)) else 0 := by
  have hc : ∀ d, ContDiff ℝ l (fun t : Fin l → ℝ => Lib.Taylor.formE (F d) (∑ i, t i • Bs i)) := fun d =>
    contDiff_formE (F d) Bs l
  have hc2 : ∀ d, ContDiff ℝ l (fun t : Fin l → ℝ => a d * Lib.Taylor.formE (F d) (∑ i, t i • Bs i)) := fun d =>
    contDiff_const.mul (hc d)
  rw [iteratedFDeriv_fun_sum_apply fun d _ => (hc2 d).contDiffAt]
  simp only [_root_.sum_apply]
  have e : ∀ d, iteratedFDeriv ℝ l (fun t : Fin l → ℝ => a d * Lib.Taylor.formE (F d) (∑ i, t i • Bs i)) 0
      (fun i => Pi.single i 1) = a d * iteratedFDeriv ℝ l (fun t : Fin l → ℝ => Lib.Taylor.formE (F d) (∑ i, t i • Bs i)) 0
      (fun i => Pi.single i 1) := by
    intro d
    simp only [← smul_eq_mul (a := a d)]
    rw [iteratedFDeriv_const_smul_apply' (hc d).contDiffAt, _root_.smul_apply]
  simp only [e]
  have hne : ∀ d ∈ S, d ≠ l → a d * iteratedFDeriv ℝ l (fun t : Fin l → ℝ => Lib.Taylor.formE (F d) (∑ i, t i • Bs i)) 0
      (fun i => Pi.single i 1) = 0 := fun d _ hd => by
    rw [iteratedFDeriv_formE_ne (F d) Bs hd, _root_.zero_apply, mul_zero]
  split_ifs with hl
  · rw [Finset.sum_eq_single_of_mem l hl hne, iteratedFDeriv_formE_eq (F l) (hF hl) Bs, mul_assoc]
  · exact Finset.sum_eq_zero fun d hd => hne d hd fun h => hl (by rw [← h]; exact hd)

omit [Fintype Co] in
theorem primeCoord_symm (Kp : Co → Co → ℝ) (hK : ∀ f f', Kp f f' = Kp f' f) (σ : Equiv.Perm (Fin 2))
    (s : Fin 2 → Co × LieIdx N) : primeCoord Kp 2 (s ∘ σ) = primeCoord Kp 2 s := by
  have hσ : σ = 1 ∨ σ = Equiv.swap 0 1 := by revert σ; decide
  rcases hσ with rfl | rfl
  · rfl
  · unfold primeCoord
    simp only [dif_pos, Function.comp_apply, Fin.zero_eta, Fin.mk_one, Equiv.swap_apply_left,
      Equiv.swap_apply_right]
    rw [hK]
    congr 1
    exact if_congr eq_comm rfl rfl

end Generic

theorem primeT_symm (p : BlockParams) (Lc Lf : ℕ+) (Kq : Kern)
    (hsym : ∀ e e', gammaT p Lc Lf Kq e e' = gammaT p Lc Lf Kq e' e) (f f' : Link (Torus Lc)) :
    primeT p Lc Lf Kq f f' = primeT p Lc Lf Kq f' f := by
  unfold primeT jmapT
  congr 1
  · exact if_congr eq_comm rfl rfl
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => ?_
    rw [hsym]
    ring

section Torus

variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}

theorem torusPj_zero' (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj) (H : HaarChart N)
    {Lc : ℕ+} (Lf : ℕ+) (B : Field (Torus Lc) (Lie N)) :
    torusPj K W H Lf 0 B = ∑ d ∈ ({2} : Finset ℕ),
      (1 / 2 : ℝ) * Lib.Taylor.formE (primeCoord (primeT K.params Lc Lf (W 0).kernel) d) B := by
  rw [Finset.sum_singleton, Lib.Taylor.formE_primeCoord]
  unfold torusPj torusKprime
  rw [if_pos rfl]

theorem torusPj_heatP (K : Construction N ε) (hHR : HeatRec.Stmt N) (hV : Vertices.Stmt N ε K)
    (hFl : Fluctuation.Stmt N ε K) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj) (H : HaarChart N) (Lc Lf : ℕ+)
    (hK : ∃ η ν : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < ν ∧ InClass η ν (W 0).kernel) (hL : (Lf : ℕ) = K.b * Lc)
    (j : ℕ) (hj : 1 ≤ j) (B : Field (Torus Lc) (Lie N)) :
    torusPj K W H Lf j B = ∑ d ∈ (Finset.Icc 1 (j + 2)).filter (fun d => (j + 2 - d) % 2 = 0),
      (d.factorial : ℝ)⁻¹ * Lib.Taylor.formE (heatOut (gammaTor K (W 0).kernel Lc Lf) (jTor K (W 0).kernel Lc Lf)
        (seedT K H q (actionForms W) Lc Lf) j d) B := by
  rw [← partP K hHR hV hFl c Cj q W H Lc Lf hK hL j B]
  unfold PT
  rw [if_neg (by omega)]
  unfold heatP
  simp only [evalFin_eq_formE]

theorem partG (K : Construction N ε) (hHR : HeatRec.Stmt N) (hV : Vertices.Stmt N ε K)
    (hFl : Fluctuation.Stmt N ε K) : HeatGauss.PartG K := by
  intro c Cj q W H Lc Lf hK hL h l hl Bs
  unfold torusGprime GprimeT
  rw [if_neg (by omega : l ≠ 0)]
  by_cases hj : l + 2 * h - 2 = 0
  · have hh : h = 0 ∧ l ≤ 2 := by omega
    have hsym := Lib.Resolvent.gammaT_symm K.params Lc Lf (W 0).kernel (Lib.Resolvent.stepMatT_posDef K hFl hK hL)
    rw [if_pos hh, hj]
    simp only [torusPj_zero']
    rw [iteratedFDeriv_sum_formE {2} (fun _ => 1 / 2) (fun d => primeCoord (primeT K.params Lc Lf (W 0).kernel) d)
      Bs ?_]
    · rcases (by omega : l = 1 ∨ l = 2) with rfl | rfl
      · rw [if_neg (by simp)]
        symm
        refine Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun α _ => ?_
        simp [primeCoord]
      · rw [if_pos (by simp)]
        norm_num [Nat.factorial]
    · intro h2 σ s
      have h3 : l = 2 := by simpa using h2
      subst h3
      exact primeCoord_symm _ (primeT_symm K.params Lc Lf (W 0).kernel hsym) σ s
  · rw [if_neg (by omega)]
    simp only [torusPj_heatP K hHR hV hFl W H Lc Lf hK hL (l + 2 * h - 2) (by omega)]
    rw [iteratedFDeriv_sum_formE _ (fun d => ((d.factorial : ℝ)⁻¹)) (fun d => heatOut (gammaTor K (W 0).kernel Lc Lf)
      (jTor K (W 0).kernel Lc Lf) (seedT K H q (actionForms W) Lc Lf) (l + 2 * h - 2) d) Bs
      fun _ σ s => (hHR.2.2 _ _ _ _ _).2 _ _ σ s, if_pos (by simp only [Finset.mem_filter, Finset.mem_Icc]; omega)]
    rw [inv_mul_cancel₀ (by positivity), one_mul]

end Torus

end YMFlow.M2.Proofs.HeatGauss
