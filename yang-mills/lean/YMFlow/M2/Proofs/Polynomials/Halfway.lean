module

public import YMFlow.M2.Proofs.Polynomials.HalfDef
public import YMFlow.M2.Proofs.Polynomials.OneRec
public import YMFlow.M2.Proofs.Polynomials.One
import YMFlow.Lib.OneStep.PJ2

/-!
# Polynomials, helper: (e.halfway), Step 1 of l.polynomials

By induction on `n`: (e.onerecursion) at the order `n` with `w = 0` (the premises from x.polybridge FeLoc,
`FePoly.fe_poly`), `𝓜_{Σ s^jY_j + 𝓡} f = Σ_i s^i Q_i + 𝓜_𝓡 f` with the local polynomials `Q_i = 𝓜_{Y_i} f`
(x.polybridge LocMG), (e.halfway) at the order `n - i` for `Q_i`, (e.rvertex) for `s^i⟨𝓜_𝓡 Q_i⟩`, `⟨1⟩ ≈ 1`
(PartOne), and the recombination by (e.formalrec) (x.polybridge Rec).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.Polynomials

open MeasureTheory ProbabilityTheory YMFlow
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ} {c₁ : ℝ} {χ₀ : ℝ → ℝ} {D : ℝ}

/-- The exponents: `v_n ≤ v_{n-i} + i/2`. -/
theorem v_le_shift (u : ℝ) {n i : ℕ} (hi : i ≤ n) :
    min (u + 1 / 2) (((n : ℝ) + 1) / 2) ≤
      (i : ℝ) / 2 + min (u + 1 / 2) ((((n - i : ℕ) : ℝ) + 1) / 2) := by
  rw [Nat.cast_sub hi]
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  rw [← min_add_add_left]
  refine le_min ((min_le_left _ _).trans (by linarith)) ((min_le_right _ _).trans (le_of_eq (by ring)))

theorem rpow_mono_exp {β x y : ℝ} (hβ : 1 ≤ β) (h : x ≤ y) : β ^ x ≤ β ^ y :=
  Real.rpow_le_rpow_of_exponent_le hβ h

/-- **The identity of the induction step.** -/
theorem halfPhi_eq (hGE : M2.GaussEquation.Stmt N ε K) (hPB : M2.PolyBridge.Stmt N) (hR : M2.Remainder.Stmt N ε K)
    (hV : M2.Vertices.Stmt N ε K) (hc₁ : LogRadius N c₁) (hχ : CutoffSpec χ₀) (H : HaarChart N) {u CW : ℝ}
    {CR : ℝ → ℝ → ℝ} {W : (F : Flow K) → (m : ℕ) → F.Def m → Fin (q + 1) → LocalAction N c Cj}
    (hW : M2.OneStepDataWith K q W u CW CR) {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)}
    (S : EventSetting F m hm1 c₁ χ₀ D) (P : MFam (Link (Torus (F.side m))) (Link (Torus (F.side (m + 1)))) N)
    {d : ℕ} (hP : P.DegLE d) (n : ℕ) (Q : ℕ → MFam (Link (Torus (F.side m))) (Link (Torus (F.side (m + 1)))) N)
    (hQ : ∀ i, 1 ≤ i → i ≤ n → (Q i).DegLE (d + i) ∧
      ∀ (A : Field (Torus (F.side m)) (Lie N)) (B : Field (Torus (F.side (m + 1))) (Lie N)),
        M2.PolyBridge.polyFn (Q i) (d + i) A B =
          MG (torusGamma K (W F m hm1.prev 0) (F.side (m + 1)) (F.side m))
            (jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel)
            (M2.PolyBridge.polyFn (vtx K H q (W F m hm1.prev) (F.side (m + 1)) (F.side m) i) (i + 2))
            (M2.PolyBridge.polyFn P d) A B)
    (V : Field (Torus (F.side (m + 1))) (SU N)) :
    halfPhi H W S P d n V =
      (S.avg (M2.PolyBridge.polyFn P d) V - S.avg (fun _ _ => (1 : ℝ)) V *
          gaussExpT (N := N) (torusGamma K (W F m hm1.prev 0) (F.side (m + 1)) (F.side m))
            (fun Z => M2.PolyBridge.polyFn P d (applyJT (jmapT K.params (F.side (m + 1)) (F.side m)
              (W F m hm1.prev 0).kernel) (S.Bfld V) + Z) (S.Bfld V)) +
        S.avg (MG (torusGamma K (W F m hm1.prev 0) (F.side (m + 1)) (F.side m))
          (jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel)
          (fun A' B => ∑ j ∈ Finset.Icc 1 n, S.s ^ j * torusYj K (W F m hm1.prev) H j A' B +
            remainderR F m hm1.prev (W F m hm1.prev) A') (M2.PolyBridge.polyFn P d)) V) +
      (S.avg (fun _ _ => (1 : ℝ)) V - 1) *
          gaussExpT (N := N) (torusGamma K (W F m hm1.prev 0) (F.side (m + 1)) (F.side m))
            (fun Z => M2.PolyBridge.polyFn P d (applyJT (jmapT K.params (F.side (m + 1)) (F.side m)
              (W F m hm1.prev 0).kernel) (S.Bfld V) + Z) (S.Bfld V)) -
      ∑ i ∈ Finset.Icc 1 n, S.s ^ i * halfPhi H W S (Q i) (d + i) (n - i) V +
      ∑ i ∈ Finset.Icc 1 n, S.s ^ i * S.avg (MG (torusGamma K (W F m hm1.prev 0) (F.side (m + 1)) (F.side m))
          (jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel)
          (fun A _ => remainderR F m hm1.prev (W F m hm1.prev) A) (M2.PolyBridge.polyFn (Q i) (d + i))) V := by
  set Γ := torusGamma K (W F m hm1.prev 0) (F.side (m + 1)) (F.side m)
  set J := jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel
  set R := remainderR F m hm1.prev (W F m hm1.prev)
  set Ys := vtx K H q (W F m hm1.prev) (F.side (m + 1)) (F.side m)
  set f := M2.PolyBridge.polyFn P d
  have hW0 := hW.2.2.1 F m hm1.prev
  have hS := covPSDT_data hGE hW F m hm1
  have hsym := gamma_symm_data hGE (W F m hm1.prev 0) hW0 F m hm1
  have hRc : ContDiff ℝ 6 R :=
    YMFlow.Lib.Taylor.contDiff_of_smoothSlices (hR.2.2.2.2.2.2.2 q c Cj F m hm1.prev (W F m hm1.prev) 0).1
  have hRd : Differentiable ℝ R := hRc.differentiable (by norm_num)
  have hΓt : ∀ e e', inTreeT K.b e → Γ e e' = 0 := fun e e' he => gammaT_tree K.params _ _ _ e e' he
  have hΓt' : ∀ e e', inTreeT K.b e' → Γ e e' = 0 := fun e e' he => by
    rw [show Γ e e' = Γ e' e from hsym e e']; exact gammaT_tree K.params _ _ _ e' e he
  have hint : ∀ (g : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ),
      Continuous (fun p : Field (Torus (F.side m)) (Lie N) × Field (Torus (F.side (m + 1))) (Lie N) => g p.1 p.2) →
      M2.AvgIntegrable S g V := fun g hg =>
    Lib.OneStep.avgIntegrable_of_continuous hc₁ hχ S V (hg.comp (continuous_id.prodMk continuous_const))
  have hMG : S.avg (MG Γ J (fun A' B => ∑ j ∈ Finset.Icc 1 n, S.s ^ j * torusYj K (W F m hm1.prev) H j A' B +
      R A') f) V = ∑ i ∈ Finset.Icc 1 n, S.s ^ i * S.avg (M2.PolyBridge.polyFn (Q i) (d + i)) V +
      S.avg (MG Γ J (fun A _ => R A) f) V := by
    rw [Lib.OneStep.avg_congr S V (h := fun A B => ∑ i ∈ Finset.Icc 1 n, S.s ^ i * M2.PolyBridge.polyFn (Q i) (d + i) A B +
      MG Γ J (fun A _ => R A) f A B) fun U => by
        rw [MG_split hΓt hΓt' n S.s (fun j => torusYj K (W F m hm1.prev) H j) Ys
          (fun j hj A B hA => torusYj_eq_vtx hV H (W F m hm1.prev) (F.side_succ hm1) hj A B hA) R hRd f
          (S.Afld U V) (fun e he => Afld_tree_all hc₁ S U V e he) (S.Bfld V)]
        congr 1
        exact Finset.sum_congr rfl fun i hi => by
          rw [(hQ i (Finset.mem_Icc.1 hi).1 (Finset.mem_Icc.1 hi).2).2]]
    have hc1 : ∀ i ∈ Finset.Icc 1 n, M2.AvgIntegrable S
        (fun A B => S.s ^ i * M2.PolyBridge.polyFn (Q i) (d + i) A B) V := fun i _ =>
      hint _ (continuous_const.mul (continuous_polyFn _ _))
    rw [Lib.OneStep.avg_add S V (Lib.OneStep.avgIntegrable_sum S V _ hc1)
      (hint _ (continuous_MG_R hS hsym J hP (hRc.of_le (by norm_num)))), Lib.OneStep.avg_sum S V _ hc1]
    congr 1
    exact Finset.sum_congr rfl fun i _ => Lib.OneStep.avg_const_mul S V _ _
  have hrec : ∀ j, j < n → formalAvgT Γ J (fun i => M2.PolyBridge.polyFn (Ys i) (i + 2)) f (j + 1) (S.Bfld V) =
      -∑ i ∈ Finset.range (j + 1), formalAvgT Γ J (fun i => M2.PolyBridge.polyFn (Ys i) (i + 2))
        (M2.PolyBridge.polyFn (Q (i + 1)) (d + (i + 1))) (j - i) (S.Bfld V) := by
    intro j hj
    rw [hPB.2.2.1 (F.side (m + 1)) (F.side m) Γ J Ys P d hS hsym (vtx_degLE hV H (W F m hm1.prev) _ _) hP j
      (S.Bfld V), Fin.sum_univ_eq_sum_range (fun i => formalAvgT Γ J (fun i => M2.PolyBridge.polyFn (Ys i) (i + 2))
        (MG Γ J (M2.PolyBridge.polyFn (Ys (i + 1)) (i + 3)) f) (j - i) (S.Bfld V))]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i + 1 ≤ n := by rw [Finset.mem_range] at hi; omega
    congr 1
    funext A B
    exact ((hQ (i + 1) (by omega) hi').2 A B).symm
  unfold halfPhi
  rw [hMG]
  exact half_algebra n S.s (S.avg f V) (S.avg (fun _ _ => (1 : ℝ)) V)
    (gaussExpT (N := N) Γ (fun Z => f (applyJT J (S.Bfld V) + Z) (S.Bfld V)))
    (S.avg (MG Γ J (fun A _ => R A) f) V)
    (fun j => formalAvgT Γ J (fun i => M2.PolyBridge.polyFn (Ys i) (i + 2)) f j (S.Bfld V))
    (fun i => S.avg (M2.PolyBridge.polyFn (Q i) (d + i)) V)
    (fun i => S.avg (MG Γ J (fun A _ => R A) (M2.PolyBridge.polyFn (Q i) (d + i))) V)
    (fun i k => formalAvgT Γ J (fun i => M2.PolyBridge.polyFn (Ys i) (i + 2)) (M2.PolyBridge.polyFn (Q i) (d + i))
      k (S.Bfld V))
    (formalAvgT_zero Γ J _ f (S.Bfld V)) hrec

end YMFlow.M2.Proofs.Polynomials
