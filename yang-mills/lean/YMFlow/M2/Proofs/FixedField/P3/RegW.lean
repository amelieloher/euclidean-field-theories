module

public import YMFlow.M2.Proofs.FixedField.P3.RegW1
public import YMFlow.M2.Proofs.FixedField.P3.Density
public import YMFlow.Lib.Misc.Misc05
import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Misc.Misc14
public import YMFlow.Lib.Taylor.Taylor24
import YMFlow.Lib.Torus.Torus13

/-!
# l.fixedfield (i), helper: `Σ_x 𝔣^𝔴(e - x) = Σ_{h,h'} K(h,h') ⟨J(h,e₁)Y₁, J(h',e₂)Y₂⟩` on `ℤ⁴`

`𝔣^𝔴(e - x) = Σ_z Q_D(J(· + z + bx, e₁)Y₁, J(· + z + bx, e₂)Y₂)` (`J(g, e - x) = J(g + bx, e)`, `Jm_shift`);
`(x, z) ↦ bx + z` is a bijection onto `ℤ⁴`; then exchange the sums (`summable_tri`) and use
`Σ_w D(h - w, h' - w) = densityForm D (h, h') = K(h,h') ⟨·,·⟩`.
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

namespace YMFlow.M2.Proofs.FixedField.P3

open YMFlow YMFlow.M2

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

variable {K : Construction N ε} {W0 : LocalAction N c Cj} {r ρ : ℝ}
  {Ustar : Field ℤ (SU N) → Field ℤ (SU N)} {Cst Lst : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}

theorem inner_Jm_Jm (hsm : ∀ g α, SmoothSlicesAt 1 (Lib.Taylor.Gα Ustar g α) 0) (h h' e₁ e₂ : Link ℤ) (Y₁ Y₂ : Lie N) :
    inner ℝ (P2.Jm Ustar h e₁ Y₁) (P2.Jm Ustar h' e₂ Y₂) = ∑ α, dJ Ustar h α e₁ Y₁ * dJ Ustar h' α e₂ Y₂ := by
  rw [← (lieBasis N).sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [real_inner_comm, P2.inner_Jm (hsm h), P2.inner_Jm (hsm h')]
  rfl

/-- **The `ℤ⁴` regrouping of the `W`-part.** -/
theorem tsum_Fw_shift (hN : 0 < N) (hρ : 0 < ρ) (hB : CritField.Body K W0 r ρ)
    (hfam : IsCritFamZ K W0 r ρ Ustar Cst Lst) (hsm : ∀ g α, SmoothSlicesAt 1 (Lib.Taylor.Gα Ustar g α) 0)
    {Df : (l : ℕ) → Form N l} {cD M CJ c₁ : ℝ} (hD : P1.Dec2 (Df 2) cD M) (hcD : 0 < cD)
    (hJ : P2.JBound Ustar K.b CJ c₁) {Kk : Kern}
    (hDF : ∀ (h h' : Link ℤ) (a a' : Lie N), densityForm Df ![h, h'] ![a, a'] = Kk h h' * inner ℝ a a')
    (e₁ e₂ : Link ℤ) (Y₁ Y₂ : Lie N) :
    ∑' x : Pt ℤ, P2.FwF (Df 2) Ustar K.b ![e₁.shiftBy x, e₂.shiftBy x] ![Y₁, Y₂] =
      ∑' hh : Link ℤ × Link ℤ, Kk hh.1 hh.2 * ∑ α, dJ Ustar hh.1 α e₁ Y₁ * dJ Ustar hh.2 α e₂ Y₂ := by
  have hb := Lib.Misc.K_b_pos K
  obtain ⟨a, ha⟩ : ∃ a : Link ℤ → Lie N, ∀ h, a h = P2.Jm Ustar h e₁ Y₁ := ⟨_, fun _ => rfl⟩
  obtain ⟨a', ha'⟩ : ∃ a' : Link ℤ → Lie N, ∀ h, a' h = P2.Jm Ustar h e₂ Y₂ := ⟨_, fun _ => rfl⟩
  obtain ⟨T, hTd⟩ : ∃ T : Pt ℤ × (Link ℤ × Link ℤ) → ℝ, ∀ p,
      T p = Df 2 ![p.2.1.shiftBy p.1, p.2.2.shiftBy p.1] ![a p.2.1, a' p.2.2] := ⟨_, fun _ => rfl⟩
  have hM := P2.dec2_M_nonneg hD
  have hCJ := hJ.1
  have hT : Summable T := by
    refine Summable.of_norm_bounded (summable_tri hcD hJ.2.1 hb e₁ (M * (CJ * ‖Y₁‖) * (CJ * ‖Y₂‖)))
      fun p => ?_
    rw [Real.norm_eq_abs, hTd]
    refine (YMFlow.Lib.Misc.abs_apply_le _ _ _ _).trans ?_
    have h1 := hD (p.2.1.shiftBy p.1) (p.2.2.shiftBy p.1)
    have h2 : ‖a p.2.1‖ ≤ CJ * Real.exp (-(c₁ * pdist (cellZ K.b p.2.1.1) e₁.1)) * ‖Y₁‖ := by
      rw [ha]; exact (P2.Jm Ustar p.2.1 e₁).le_opNorm Y₁ |>.trans (by gcongr; exact hJ.2.2 _ _)
    have h3 : ‖a' p.2.2‖ ≤ CJ * ‖Y₂‖ := by
      rw [ha']; exact (P2.Jm Ustar p.2.2 e₂).le_opNorm Y₂ |>.trans (by gcongr; exact hJ.le _ _)
    simp only [Link.shiftBy] at h1
    calc ‖Df 2 ![p.2.1.shiftBy p.1, p.2.2.shiftBy p.1]‖ * (‖a p.2.1‖ * ‖a' p.2.2‖) ≤
        (M * Real.exp (-(cD * ((pdist (p.2.1.1 - p.1) 0 : ℝ) + pdist (p.2.2.1 - p.1) 0)))) *
          ((CJ * Real.exp (-(c₁ * pdist (cellZ K.b p.2.1.1) e₁.1)) * ‖Y₁‖) * (CJ * ‖Y₂‖)) := by
          gcongr
          exact h1
      _ = _ := by ring
  -- step A: the form at the shifted links
  have hA : ∀ x : Pt ℤ, P2.FwF (Df 2) Ustar K.b ![e₁.shiftBy x, e₂.shiftBy x] ![Y₁, Y₂] =
      ∑ z : Dir → Fin K.b, ∑' hh : Link ℤ × Link ℤ, T (cellEquiv hb (x, z), hh) := fun x => by
    rw [P2.FwF_apply hD hcD hJ]
    simp only [P2.Bw, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine Finset.sum_congr rfl fun z _ => ?_
    unfold P1.Qp
    rw [← ((Lib.Torus.shE (cellEquiv hb (x, z))).prodCongr (Lib.Torus.shE (cellEquiv hb (x, z)))).tsum_eq
      (fun hh => T (cellEquiv hb (x, z), hh))]
    refine tsum_congr fun gg => ?_
    rw [hTd]
    have hs : ∀ g : Link ℤ, (Lib.Torus.shE (cellEquiv hb (x, z)) g).shiftBy (cellEquiv hb (x, z)) = g := fun g => by
      simp [P2.shLe_apply, Lib.Misc.tl, Link.shiftBy]
    have hj : ∀ (g e : Link ℤ) (Y : Lie N), P2.jf Ustar z (e.shiftBy x) Y g =
        P2.Jm Ustar (Lib.Torus.shE (cellEquiv hb (x, z)) g) e Y := fun g e Y => by
      simp only [P2.jf]
      rw [← Jm_shift hN hρ hB hfam hsm x]
      congr 2
      simp only [P2.shLe_apply, Lib.Misc.tl, Equiv.coe_fn_mk, cellEquiv, Prod.mk.injEq, and_true]
      abel
    simp only [Equiv.prodCongr_apply, Prod.map, hs, hj, ha, ha']
  -- step B
  have hQ : Summable fun w => ∑' hh : Link ℤ × Link ℤ, T (w, hh) := hT.prod
  have hQc := (cellEquiv hb).summable_iff.2 hQ
  have hB' : ∑' x : Pt ℤ, ∑ z : Dir → Fin K.b, ∑' hh : Link ℤ × Link ℤ, T (cellEquiv hb (x, z), hh) =
      ∑' w, ∑' hh : Link ℤ × Link ℤ, T (w, hh) := by
    have h1 : (∑' p : Pt ℤ × (Dir → Fin K.b), ∑' hh : Link ℤ × Link ℤ, T (cellEquiv hb p, hh)) =
        ∑' x : Pt ℤ, ∑' z : Dir → Fin K.b, ∑' hh : Link ℤ × Link ℤ, T (cellEquiv hb (x, z), hh) :=
      hQc.tsum_prod' fun x => Summable.of_finite
    calc _ = ∑' x : Pt ℤ, ∑' z : Dir → Fin K.b, ∑' hh : Link ℤ × Link ℤ, T (cellEquiv hb (x, z), hh) :=
          tsum_congr fun x => (tsum_fintype _).symm
      _ = ∑' p : Pt ℤ × (Dir → Fin K.b), ∑' hh : Link ℤ × Link ℤ, T (cellEquiv hb p, hh) := h1.symm
      _ = _ := (cellEquiv hb).tsum_eq (fun w => ∑' hh : Link ℤ × Link ℤ, T (w, hh))
  simp only [hA]
  rw [hB', ← Summable.tsum_comm (f := fun w hh => T (w, hh)) hT]
  refine tsum_congr fun hh => ?_
  -- step E
  have hsd := P3.summable_shift (F := Df 2) hcD (C := M) (fun es => by
    have := hD (es 0) (es 1)
    have he : es = ![es 0, es 1] := by funext i; fin_cases i <;> rfl
    rw [he]; exact this) ![hh.1, hh.2]
  have hE := P3.densityForm_apply' (f := Df) hsd ![a hh.1, a' hh.2]
  rw [hDF] at hE
  rw [ha, ha', inner_Jm_Jm hsm] at hE
  rw [hE]
  refine tsum_congr fun w => ?_
  rw [hTd, ha, ha']
  congr 2
  funext i; fin_cases i <;> rfl

end YMFlow.M2.Proofs.FixedField.P3
