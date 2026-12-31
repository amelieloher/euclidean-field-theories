module

public import YMFlow.M2.Proofs.ScalingAll.Maxw
import YMFlow.Lib.Misc.Misc12
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Misc.Misc30
public import YMFlow.Lib.Series.Series03
public import YMFlow.Lib.Torus.Torus01
import YMFlow.Lib.Torus.Torus08
import YMFlow.Lib.Torus.Torus10

/-!
# The symbol of `J_{m,j}^*k`: the bound `Cb^{-2j}B|h|⁴` and the Maxwell coefficient
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.ScalingAll

open YMFlow Matrix

/-- **The symbol bound** for `J_{m,j}^*k`, with one constant for all `m ≤ ∞`, `j` and `k`. -/
theorem pk_bound {N : ℕ} {ε : ℝ} {K : Construction N ε} (hKm : M2.KmAll.Stmt N ε K)
    (hL : M2.LiftAll.Stmt N ε K) (hSym : Symbols.Stmt N ε K) :
    ∃ Cs : ℝ, 0 ≤ Cs ∧ ∀ (i : Idx K.params) (j : ℕ) (k : Kern), k.TransInv →
      ∀ {r r' : ℝ}, Lib.Torus.RowB k r → Lib.Series.ColB k r' →
      (∀ q, k.symbolK q = piK q * k.symbolK q * piK q) →
      ∀ {B : ℝ}, 0 ≤ B → (∀ q ∈ kbox, mnorm (k.symbolK q) ≤ B * hsq q ^ 2) → ∀ u,
        mnorm ((pk (jm K.params i j) k).symbolK u) ≤
          Cs * ((K.params.b : ℝ)⁻¹) ^ (2 * j) * B * hsq u ^ 2 := by
  have hb := K.b_odd
  have hb1 : 1 ≤ K.params.b := hb.pos
  obtain ⟨cL, CL, hcL, -, hlift⟩ := lift_body hL
  obtain ⟨c, ν, C, -, -, -, hC, hbody⟩ := body_Kc hKm
  obtain ⟨cS0, Cc, -, hCc, hS⟩ := hSym
  have hCc0 := hCc.le
  have hE := symE_nonneg hC.le
  have hD := symD_nonneg hC.le
  refine ⟨256 * symE C ^ 2 * symD C ^ 2 * Cc, by positivity, fun i j k hT r r' hr hr' hpj B hB hkB u => ?_⟩
  obtain ⟨G0, hG0⟩ := hbody i 0
  obtain ⟨Gj, hGj⟩ := hbody i j
  have hJr := body_rowB hb1 hcL (hlift i j)
  have hJc := body_colB hb1 hcL (hlift i j)
  have h := pk_symbol_le hb hcL hG0 hC.le hGj hC.le (hlift i j) (hS j).2.2.1 hCc.le hT hr'
    (fun e => (hr e).1) (fun q _ => hpj q)
    (fun a a' => rowB_origin (pk_rowB hJr hJc hr) a a') hB hkB u
  refine h.trans (le_of_eq ?_)
  ring

theorem k1_mat_bound {M M0 S : Matrix Dir Dir ℂ} {π B C : ℝ} {q : Dir → ℝ} (hq : q ∈ kbox)
    (h1 : mnorm (M - (π : ℂ) • S) ≤ B * kEuc q ^ 4) (h2 : mnorm (M0 - S) ≤ C * kEuc q ^ 4)
    (hB : 0 ≤ B) (hC : 0 ≤ C) :
    mnorm (M - (π : ℂ) • M0) ≤ ((B + |π| * C) * (Real.pi ^ 2 / 4) ^ 2) * hsq q ^ 2 := by
  have h4 := kEuc4_le_hsq2 hq
  have e : M - (π : ℂ) • M0 = (M - (π : ℂ) • S) - (π : ℂ) • (M0 - S) := by
    rw [smul_sub]; abel
  rw [e]
  refine (Lib.Misc.mnorm_sub _ _).trans ?_
  have h3 := Lib.Misc.mnorm_smul_Fluctuation (π : ℂ) (M0 - S)
  rw [Complex.norm_real, Real.norm_eq_abs] at h3
  have hk4 : 0 ≤ kEuc q ^ 4 := by positivity
  have hπ := abs_nonneg π
  calc mnorm (M - (π : ℂ) • S) + mnorm ((π : ℂ) • (M0 - S))
      ≤ B * kEuc q ^ 4 + |π| * (C * kEuc q ^ 4) := by gcongr; exact h3.trans (by gcongr)
    _ = (B + |π| * C) * kEuc q ^ 4 := by ring
    _ ≤ (B + |π| * C) * ((Real.pi ^ 2 / 4) ^ 2 * hsq q ^ 2) := by gcongr
    _ = _ := by ring

theorem three_le {X Y Z : Matrix Dir Dir ℂ} {a b c : ℝ} (hX : mnorm X ≤ a) (hY : mnorm Y ≤ b)
    (hZ : mnorm Z ≤ c) : mnorm (X + Y + Z) ≤ a + b + c :=
  (Lib.Misc.mnorm_add _ _).trans (add_le_add ((Lib.Misc.mnorm_add _ _).trans (add_le_add hX hY)) hZ)

theorem smul_mnorm_le {X : Matrix Dir Dir ℂ} (π : ℝ) {a : ℝ} (h : mnorm X ≤ a) :
    mnorm ((π : ℂ) • X) ≤ |π| * a := by
  refine (Lib.Misc.mnorm_smul_Fluctuation _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

theorem d_bound {X : Matrix Dir Dir ℂ} {D : ℝ} {q : Dir → ℝ} (h : mnorm X ≤ D * hsq q ^ 2) :
    mnorm X ≤ max D 0 * 4 * kEuc q ^ 3 := by
  have h3 := hsq2_le_kEuc3 q
  have hq0 := Lib.Misc.hsq_nonneg q
  calc _ ≤ D * hsq q ^ 2 := h
    _ ≤ max D 0 * hsq q ^ 2 := by gcongr; exact le_max_left _ _
    _ ≤ max D 0 * (4 * kEuc q ^ 3) := by gcongr
    _ = _ := by ring

/-- **The Maxwell coefficient** of `J_{m,j}^*k` is that of `k`, when `|k̂ - πK̂₀| ≤ B|k|⁴`. -/
theorem pk_maxwell {N : ℕ} {ε : ℝ} {K : Construction N ε} (hKm : M2.KmAll.Stmt N ε K)
    (hFl : Fluctuation.Stmt N ε K) (hL : M2.LiftAll.Stmt N ε K) (hSym : Symbols.Stmt N ε K)
    (i : Idx K.params) (j : ℕ) (k : Kern) (hT : k.TransInv)
    {r r' : ℝ} (hr : Lib.Torus.RowB k r) (hr' : Lib.Series.ColB k r')
    (hpj : ∀ q, k.symbolK q = piK q * k.symbolK q * piK q) (π B : ℝ) (hB : 0 ≤ B)
    (hkB : ∀ q, mnorm (k.symbolK q - (π : ℂ) • symbolK0 q) ≤ B * kEuc q ^ 4) :
    (pk (jm K.params i j) k).HasMaxwell π := by
  have hb1 : 1 ≤ K.params.b := K.b_odd.pos
  obtain ⟨Cs, hCs, hbound⟩ := pk_bound hKm hL hSym
  obtain ⟨cL, CL, hcL, -, hlift⟩ := lift_body hL
  obtain ⟨c, ν, C, -, -, -, hC, hbody⟩ := body_Kc hKm
  obtain ⟨η, ν', hη, hη1, hν', hcl⟩ := class_all hKm
  obtain ⟨D, hD⟩ := resid hKm hFl hL hSym j i
  obtain ⟨G0, hG0⟩ := hbody i 0
  obtain ⟨Gj, hGj⟩ := hbody i j
  obtain ⟨-, Cj, hCj⟩ := hGj.2.2.2.2.2.2.1
  have hw : ∀ n, (Kc K.params i n).wnorm ν' ≠ ⊤ := fun n =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hcl i n).2.2.1
  set K0 := Kc K.params i 0
  set J := jm K.params i j
  have hK0r := wnorm_rowB hν'.le (hw 0)
  have hJr := body_rowB hb1 hcL (hlift i j)
  have hJc := body_colB hb1 hcL (hlift i j)
  set k1 := k - π • K0
  have hk1T : k1.TransInv := Lib.Misc.transInv_sub_KmAll hT (smul_transInv hG0.2.1.2.1 π)
  have hsym1 : ∀ q, k1.symbolK q = k.symbolK q - (π : ℂ) • K0.symbolK q := fun q => by
    rw [(@Lib.Torus.symbolK_sub _ _ (rowB_origin hr) (rowB_origin ((YMFlow.M2.Proofs.ScalingAll.RowB.smul hK0r) π))), Lib.Torus.symbol_smul]
  have hk1p : ∀ q, k1.symbolK q = piK q * k1.symbolK q * piK q := fun q => by
    rw [hsym1]; exact proj_sub_smul (hpj q) (body_proj hG0 q) _
  have hk1B : ∀ q ∈ kbox, mnorm (k1.symbolK q) ≤
      ((B + |π| * C) * (Real.pi ^ 2 / 4) ^ 2) * hsq q ^ 2 := fun q hq => by
    rw [hsym1]; exact k1_mat_bound hq (hkB q) (hG0.2.2.2.1 q).2.2 hB hC.le
  have hBk : 0 ≤ (B + |π| * C) * (Real.pi ^ 2 / 4) ^ 2 := by positivity
  have hP1 := hbound i j k1 hk1T ((YMFlow.M2.Proofs.ScalingAll.RowB.sub hr) ((YMFlow.M2.Proofs.ScalingAll.RowB.smul hK0r) π))
    ((YMFlow.M2.Proofs.ScalingAll.ColB.sub hr') ((YMFlow.M2.Proofs.ScalingAll.ColB.smul (wnorm_colB hν'.le (hw 0))) π)) hk1p hBk hk1B
  have hPr := pk_rowB hJr hJc hr
  have hPr0 := pk_rowB hJr hJc hK0r
  have e1 : pk J k1 = pk J k - π • pk J K0 := by
    rw [pk_sub hJr hJc hr ((YMFlow.M2.Proofs.ScalingAll.RowB.smul hK0r) π), pk_smul]
  have s1 : (pk J k1).symbolK = fun q => (pk J k).symbolK q - (π : ℂ) • (pk J K0).symbolK q := by
    funext q; rw [e1, (@Lib.Torus.symbolK_sub _ _ (rowB_origin hPr) (rowB_origin ((YMFlow.M2.Proofs.ScalingAll.RowB.smul hPr0) π))), Lib.Torus.symbol_smul]
  have s2 : ∀ q, (pk J K0 - Kc K.params i j).symbolK q = (pk J K0).symbolK q - (Kc K.params i j).symbolK q :=
    (@Lib.Torus.symbolK_sub _ _ (rowB_origin hPr0) (rowB_origin (wnorm_rowB hν'.le (hw j))))
  refine ⟨rowB_origin hPr, Cs * ((K.params.b : ℝ)⁻¹) ^ (2 * j) * ((B + |π| * C) * (Real.pi ^ 2 / 4) ^ 2) * 4 +
    |π| * (max D 0 * 4) + |π| * Cj, fun q => ?_⟩
  have e : (pk J k).symbolK q - (π : ℂ) • symbolK0 q = (pk J k1).symbolK q +
      (π : ℂ) • (pk J K0 - Kc K.params i j).symbolK q +
      (π : ℂ) • ((Kc K.params i j).symbolK q - ((1 : ℝ) : ℂ) • symbolK0 q) := by
    rw [s1, s2]; simp only [Complex.ofReal_one, one_smul, smul_sub]; abel
  rw [e]
  have hB2 := smul_mnorm_le π (d_bound (hD q))
  have hC3 := smul_mnorm_le π (hCj q)
  have hA' : mnorm ((pk J k1).symbolK q) ≤
      Cs * ((K.params.b : ℝ)⁻¹) ^ (2 * j) * ((B + |π| * C) * (Real.pi ^ 2 / 4) ^ 2) * (4 * kEuc q ^ 3) :=
    (hP1 q).trans (by
      have := hsq2_le_kEuc3 q
      have : 0 ≤ ((K.params.b : ℝ)⁻¹) ^ (2 * j) := by positivity
      gcongr)
  exact (three_le hA' hB2 hC3).trans (le_of_eq (by ring))

end YMFlow.M2.Proofs.ScalingAll
