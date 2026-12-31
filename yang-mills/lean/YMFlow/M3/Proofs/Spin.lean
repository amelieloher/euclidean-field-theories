module

public import YMFlow.M3.Statements.Frames
public import YMFlow.Lib.Laplace.Laplace08

/-!
# x.spin (B:128-146): the symbols of `𝒦 + 𝒟𝒟*` in transport frames

`𝒦𝒟 = 0` (l.image (ii), helper TK); the coefficients `[t^j]Φ(e,e')`, `Φ(t) = Υ(m',m)(𝒦(t) + 𝒟(t)𝒟(t)*)`, are
invariant under translations and the inversion (helper Shift) and dominated uniformly in `‖X‖ ≤ 1` with all
polynomial weights (helper Bnd); the frame symbols are Fourier series (helper Frame, Four*); the order zero is
`H(0) + 𝒟𝒟*⁰` with `H(0)` the limit of the kernels `K_m` (helpers Kappa, Sym0, Ord0, Sym); the order one is
`-2Ω ad X` at `k = 0` (helper Order1).
-/

public section

namespace YMFlow.M3.Proofs.Spin

open YMFlow YMFlow.LocalTerms YMFlow.M3

theorem le_C {f : Dir → ℝ} (hf : ∀ i, 0 ≤ f i) (i : Dir) : f i ≤ ∑ i, f i :=
  Finset.single_le_sum (fun i _ => hf i) (Finset.mem_univ i)

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε), (_root_.YMFlow.M2.Image.Stmt N ε K) →
    (_root_.YMFlow.M2.Covariant.Stmt) → _root_.YMFlow.M3.Spin.Stmt N ε K := by
  intro N ε K hI _ q _ Fd
  let W0 := (Fd.Winf 0).toLocalTerms
  let B : ℕ → Dir → ℝ := fun M i => Lib.Laplace.Bd W0 (Lib.Laplace.eO i) M
  have hB : ∀ M i, 0 ≤ B M i := fun M i => Lib.Laplace.Bd_nonneg W0 (Lib.Laplace.eO i) M
  refine ⟨fun m => ∑ i, B (max m 4) i + ∑ i, B (max m 2) i + ∑ i, B m i, fun X hX => ?_⟩
  dsimp only
  refine ⟨Lib.Taylor.Dker0_mulSummable_left _ X, Lib.Taylor.Dker0_mulSummable_adj X, Lib.Laplace.KD_zero hI (Fd.Winf 0) hX, ?_, ?_⟩
  · intro j e α β
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun e' => ?_)
      ((Lib.Taylor.summable_dom_weight W0 e 0).congr fun e' => by rw [pow_zero, mul_one])
    rw [Lib.Laplace.cf_eq_tc W0 hX]
    exact Lib.Taylor.abs_tcM_Phi_le W0 hX e e' (by omega) α β
  · intro e i' α β m k _
    have hk0 : 0 ≤ enorm4 k ^ (4 - m) := pow_nonneg (Real.sqrt_nonneg _) _
    have hk1 : 0 ≤ enorm4 k ^ (2 - m) := pow_nonneg (Real.sqrt_nonneg _) _
    have h4 := le_C (hB (max m 4)) e.2
    have h2 := le_C (hB (max m 2)) e.2
    have h0 := le_C (hB m) e.2
    have s4 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hB (max m 4) i
    have s2 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hB (max m 2) i
    have s0 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hB m i
    refine ⟨?_, ?_, ?_⟩
    · have h := Lib.Laplace.sym0_bound Fd hX e.2 i' α β m k
      have e0 : ∀ k, frameSymbol X linkSites linkSites (Kker (Fd.Winf 0).toLocalTerms X + (Dker0 X).mul (Dker0 X).adj) (Lib.OneStep.wv i') 0 k e
          α β = Lib.Torus.gS (Lib.Laplace.cc W0 X i' 0 (Lib.Laplace.eO e.2) α β) (Lib.Misc.dv (Lib.Laplace.eO e.2)) k := fun k => Lib.Laplace.frameSymbol_eq W0 hX i' 0 k e α β
      simp only [show (fun (e' : Link ℤ) => if e'.2 = i' then (1 : ℝ) else 0) = Lib.OneStep.wv i' from rfl, e0]
      refine h.trans (mul_le_mul_of_nonneg_right ?_ hk0)
      linarith
    · have h := Lib.Laplace.sym1_bound (Fd.Winf 0) hX e.2 i' α β _ (Lib.Laplace.sum_cc1 hI Fd hX e.2 i' α β) m k
      have e1 : ∀ k, frameSymbol X linkSites linkSites (Kker (Fd.Winf 0).toLocalTerms X + (Dker0 X).mul (Dker0 X).adj) (Lib.OneStep.wv i') 1 k e
          α β = Lib.Torus.gS (Lib.Laplace.cc W0 X i' 1 (Lib.Laplace.eO e.2) α β) (Lib.Misc.dv (Lib.Laplace.eO e.2)) k := fun k => Lib.Laplace.frameSymbol_eq W0 hX i' 1 k e α β
      simp only [show (fun (e' : Link ℤ) => if e'.2 = i' then (1 : ℝ) else 0) = Lib.OneStep.wv i' from rfl, e1]
      refine h.trans (mul_le_mul_of_nonneg_right ?_ hk1)
      linarith
    · have h := Lib.Laplace.sym2_bound W0 hX e.2 i' α β m k
      have e2 : ∀ k, frameSymbol X linkSites linkSites (Kker (Fd.Winf 0).toLocalTerms X + (Dker0 X).mul (Dker0 X).adj) (Lib.OneStep.wv i') 2 k e
          α β = Lib.Torus.gS (Lib.Laplace.cc W0 X i' 2 (Lib.Laplace.eO e.2) α β) (Lib.Misc.dv (Lib.Laplace.eO e.2)) k := fun k => Lib.Laplace.frameSymbol_eq W0 hX i' 2 k e α β
      simp only [show (fun (e' : Link ℤ) => if e'.2 = i' then (1 : ℝ) else 0) = Lib.OneStep.wv i' from rfl, e2]
      refine h.trans ?_
      linarith

end YMFlow.M3.Proofs.Spin
