module

public import YMFlow.M3.Proofs.Retained.DiagT

/-!
# x.retained, stage E14: the jets of the torus coefficients at the flat field

`torus_jets`: the derivatives at the flat field of the torus sums converge to the cover forms. `rep_jets`: by x.reproduction the derivatives at
the flat field of `F_h - (W_h + [h ≥ 1]a_hW₀)` tend to zero, the hypothesis of `lhs_lim`.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology
open YMFlow.Lib.Laplace
open YMFlow.Lib.Taylor hiding D3
open YMFlow.Lib.Ward hiding Lg_near
open YMFlow.Lib.Critical hiding hJ rJ
open scoped Classical

namespace YMFlow.M3.Proofs.Retained

variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The zero line. -/
theorem zero_cline {L : ℕ → ℕ+} (hL : Tendsto (fun m => (L m : ℕ)) atTop atTop) (θ : ℝ) :
    CLine hL θ (fun m => (0 : Field (Torus (L m)) (Lie N))) fun _ => 0 := by
  have e : ∀ m ℓ, crd (0 : Field (Torus (L m)) (Lie N)) ℓ = 0 := fun m ℓ => inner_zero_right _
  refine ⟨⟨0, le_rfl, Eventually.of_forall fun m ℓ => ?_⟩, fun ℓ => ?_⟩
  · rw [e, abs_zero, zero_mul]
  · simp only [e]; exact tendsto_const_nhds

/-- **The derivatives of the torus sums at the flat field.** -/
theorem torus_jets (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ = 1) {L : ℕ → ℕ+} (hL : Tendsto (fun m => (L m : ℕ)) atTop atTop) {d : ℕ}
    (is : Fin (d + 1) → FLab N) : Tendsto (fun m => dirDeriv (fun B => W.onTorus (expField B)) 0 (fun r => projLink (L m) (is r).1)
      fun r => lieBasis N (is r).2) atTop (𝓝 (coverForm W.a (d + 1) (Nat.succ_pos d) (lk is) (bs is))) := by
  have h := act_cl W (fun θ _ => zero_cline (N := N) hL θ) is (Nat.zero_le 2)
  have e1 : ∀ m, (taylorCoeff 0 fun s : ℝ => dirDeriv (fun B => W.onTorus (expMul B (expField (s • (0 : Field (Torus (L m)) (Lie N)))))) 0
      (fun r => projLink (L m) (is r).1) fun r => lieBasis N (is r).2) =
        dirDeriv (fun B => W.onTorus (expField B)) 0 (fun r => projLink (L m) (is r).1) fun r => lieBasis N (is r).2 := fun m => by
    rw [Lib.Taylor.taylorCoeff_zero_eq]
    refine congrArg (fun F => dirDeriv F 0 (fun r => projLink (L m) (is r).1) fun r => lieBasis N (is r).2) (funext fun B => ?_)
    have e : expField ((0 : ℝ) • (0 : Field (Torus (L m)) (Lie N))) = 1 := by
      rw [smul_zero]; exact funext fun _ => YMFlow.Lib.SUChart.expSU_zero'
    rw [e, expMul_one]
  have e2 : (∑' q : Pt ℤ × Finset (Link ℤ), wZ W (fun _ => True) (lnJ fun _ => 0) 0 is q.1 q.2) =
      coverForm W.a (d + 1) (Nat.succ_pos d) (lk is) (bs is) := by
    have h1 := act_F1 W X hX is (Nat.zero_le 2)
    rw [Lib.Taylor.taylorCoeff_zero_eq, magField_zero, act_flat W (lk is) (bs is) (Nat.succ_pos d)] at h1
    exact h1
  rw [e2] at h
  exact h.congr e1

/-- The first derivatives of the torus sums vanish. -/
theorem torus_one (H : HaarChart N) (W : LocalTerms N c Cj) (L : ℕ+) (es : Fin 1 → Link (Torus L)) (Ys : Fin 1 → Lie N) :
    dirDeriv (fun B => W.onTorus (expField B)) 0 es Ys = 0 := by
  rw [dirDeriv_eq_iter ((contDiff_infty.1 (contDiff_onTorus_exp H W L) 1).contDiffAt), iteratedFDeriv_one_apply, fderiv_onTorus_exp_zero H W L]
  rfl

/-- `D(f - (g + ah)) = Df - (Dg + aDh)`. -/
theorem dir_comb {L : ℕ+} {f g h : Field (Torus L) (Lie N) → ℝ} {d : ℕ} (hf : ContDiffAt ℝ d f 0) (hg : ContDiffAt ℝ d g 0)
    (hh : ContDiffAt ℝ d h 0) (a : ℝ) (es : Fin d → Link (Torus L)) (Ys : Fin d → Lie N) :
    dirDeriv (fun x => f x - (g x + a * h x)) 0 es Ys = dirDeriv f 0 es Ys - (dirDeriv g 0 es Ys + a * dirDeriv h 0 es Ys) := by
  rw [dirDeriv_eq_iter hf, dirDeriv_eq_iter hg, dirDeriv_eq_iter hh, dirDeriv_eq_iter (hf.sub (hg.add (contDiffAt_const.mul hh)))]
  exact eq_sub_of_add_eq (it_comb hf hg hh a _)

/-- **The jets of the torus coefficients.** -/
theorem rep_jets {K : Construction N ε} (hR : Reproduction.Stmt N ε K) (H : HaarChart N) {q : ℕ} (hq : 2 ≤ q) (Fd : M2.PertFlow K q) {X : Lie N}
    (hX : ‖X‖ = 1) {L : ℕ → ℕ+} (hL : Tendsto (fun m => (L m : ℕ)) atTop atTop) {F : (m : ℕ) → Fin 4 → Field (Torus (L m)) (SU N) → ℝ}
    (hF : ∀ m, IsLaplaceCoeffs K (fun h : Fin 3 => Fd.Winf ⟨h, by omega⟩) (L m) (F m)) (h : Fin 3) {k : ℕ} (h1 : 1 ≤ k) (hk : k + 2 * (h : ℕ) ≤ 6)
    (is : Fin k → FLab N) : Tendsto (fun m => dirDeriv (fun B => F m (Fin.castLE (by omega) h) (expField B) -
      ((Fd.Winf ⟨h, by omega⟩).onTorus (expField B) + (if h = 0 then 0 else Fd.ainf h) * (Fd.Winf ⟨(0 : Fin 3), by omega⟩).onTorus (expField B))) 0
        (fun r => projLink (L m) (is r).1) fun r => lieBasis N (is r).2) atTop (𝓝 0) := by
  obtain ⟨-, r1, r2⟩ := hR q hq Fd
  have sF : ∀ m, ContDiffAt ℝ k (fun B => F m (Fin.castLE (by omega) h) (expField B)) 0 := fun m => by
    have := smT_chart ((hF m).1 (Fin.castLE (by omega) h)) 1 k
    simpa only [expMul_one] using this
  have sW : ∀ (j : Fin (q + 1)) m, ContDiffAt ℝ k (fun B : Field (Torus (L m)) (Lie N) => (Fd.Winf j).onTorus (expField B)) 0 := fun j m =>
    (contDiff_infty.1 (contDiff_onTorus_exp H (Fd.Winf j).toLocalTerms (L m)) k).contDiffAt
  simp only [dir_comb (sF _) (sW _ _) (sW _ _)]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' h1
  by_cases hd : d = 0
  · subst hd
    refine tendsto_const_nhds.congr fun m => ?_
    rw [torus_one H (Fd.Winf _).toLocalTerms, torus_one H (Fd.Winf _).toLocalTerms]
    have e1 : (fun r : Fin 1 => projLink (L m) (is r).1) = ![projLink (L m) (is 0).1] := funext fun r => by fin_cases r; rfl
    have e2 : (fun r : Fin 1 => lieBasis N (is r).2) = ![lieBasis N (is 0).2] := funext fun r => by fin_cases r; rfl
    rw [e1, e2, r1 (L m) (F m) (hF m)]
    ring
  · have l1 := r2 L F hL hF h (d + 1) (by omega) hk (fun r => (is r).1) fun r => lieBasis N (is r).2
    have l2 := torus_jets (Fd.Winf ⟨h, by omega⟩).toLocalTerms hX hL is
    have l3 := torus_jets (Fd.Winf ⟨(0 : Fin 3), by omega⟩).toLocalTerms hX hL is
    refine (l1.sub (l2.add (l3.const_mul (if h = 0 then 0 else Fd.ainf h)))).trans (le_of_eq (congrArg 𝓝 ?_))
    split_ifs with h0
    · rw [zero_mul]; exact sub_self _
    · exact sub_self _

end YMFlow.M3.Proofs.Retained
