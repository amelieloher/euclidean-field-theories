module

public import YMFlow.M2.Proofs.CritCoeff.Inst.Bounds
public import YMFlow.M2.Proofs.CritCoeff.Lat.Cmp
public import YMFlow.M2.Proofs.CritCoeff.Lat.PerRes
public import YMFlow.Lib.Critical.Critical01
public import YMFlow.Lib.Critical.Critical03
public import YMFlow.Lib.Critical.Critical06
import YMFlow.Lib.LatticeSym.LatticeSym01
import YMFlow.Lib.Misc.Misc14
import YMFlow.Lib.Resolvent.Resolvent05
import YMFlow.Lib.Series.Series02

/-!
# The comparison of a torus with `ℤ⁴`
-/

@[expose] public section

noncomputable section

open scoped ENNReal Topology

namespace YMFlow.M2.Proofs.CritCoeff

variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {c : ℝ} {Cj : ℕ → ℝ} {K : Construction N ε} {h : Lib.Critical.SUFacts N c₁}
  {W0 : LocalAction N c Cj} {D : Lib.Critical.JetC K h} {Lc Lf : ℕ+} {G cM r ρB l₀ δ r' : ℝ} {Kb : ℕ → ℝ}

theorem proj_ne {L : ℕ+} {e e' : Link ℤ} (h1 : projLink L e = projLink L e') (h2 : e ≠ e') : (L : ℕ) ≤ pdist e.1 e'.1 := by
  refine pdist_proj_far (congrArg Prod.fst h1 :) fun h3 => h2 ?_
  have h4 : e.2 = e'.2 := (congrArg Prod.snd h1 :)
  exact Prod.ext h3 h4

/-- Images of the slots are far from the anchor. -/
theorem far_slots {m n : ℕ} (xs : Fin m → Pt ℤ) (fs : Fin n → Link ℤ) {i : Fin m} {e : Link ℤ} (hi : xs i = cellZ K.b e.1)
    (hd : (ptDiam (Fin.append xs fun i => (fs i).1) : ℝ) ≤ (Lc : ℝ) / 2) (f : Link ℤ) (j : Fin n)
    (h1 : projLink Lc (fs j) = projLink Lc f) (h2 : fs j ≠ f) : (Lc : ℝ) / 2 ≤ (Lib.Critical.LZ K).d e ((Lib.Critical.LZ K).rdQ f lk1) := by
  have h3 := proj_ne h1 h2
  have h4 := Lib.Series.le_ptDiam (Fin.append xs fun i => (fs i).1) (Fin.natAdd m j) (Fin.castAdd n i)
  rw [Fin.append_right, Fin.append_left, hi] at h4
  have h5 := Lib.LatticeSym.pdist_triangle (fs j).1 (cellZ K.b e.1) f.1
  have h6 := dist_coarse_Z (K := K) e f
  have h3' : ((Lc : ℕ) : ℝ) ≤ pdist (fs j).1 f.1 := by exact_mod_cast h3
  have h4' : (pdist (fs j).1 (cellZ K.b e.1) : ℝ) ≤ ptDiam (Fin.append xs fun i => (fs i).1) := by exact_mod_cast h4
  have h5' : (pdist (fs j).1 f.1 : ℝ) ≤ pdist (fs j).1 (cellZ K.b e.1) + pdist (cellZ K.b e.1) f.1 := by exact_mod_cast h5
  linarith

/-- Images of the second free link are far from the first. -/
theorem far_free (hL : (Lf : ℕ) = K.b * Lc) {n : ℕ} (fs : Fin n → Link ℤ) {p q q₁ : FreeLinkZ K.b N}
    (hd : (ptDiam (Fin.append ![cellZ K.b p.1.1.1, cellZ K.b q.1.1.1] fun i => (fs i).1) : ℝ) ≤ (Lc : ℝ) / 2)
    (h1 : (covT (K := K) hL).pL (N := N) q₁ = (covT hL).pL q) (h2 : q₁ ≠ q) :
    max 0 ((Lc : ℝ) / 2 - 1) ≤ (YMFlow.M2.Proofs.CritCoeff.Lat.dFL (Lib.Critical.LZ K)) N p q₁ := by
  refine max_le ((Lib.Critical.LZ K).pd.nonneg _ _) ?_
  have h3 := congrArg Subtype.val h1
  have h4 : projLink Lf q₁.1.1 = projLink Lf q.1.1 := (congrArg Prod.fst h3 :)
  have h5 : q₁.1.2 = q.1.2 := (congrArg Prod.snd h3 :)
  have h6 := proj_ne h4 fun h7 => h2 (Subtype.ext (Prod.ext h7 h5))
  have h7 := Lib.Series.le_ptDiam (Fin.append ![cellZ K.b p.1.1.1, cellZ K.b q.1.1.1] fun i => (fs i).1) (Fin.castAdd n 0)
    (Fin.castAdd n 1)
  rw [Fin.append_left, Fin.append_left] at h7
  have h7' : (pdist (cellZ K.b p.1.1.1) (cellZ K.b q.1.1.1) : ℝ) ≤ (Lc : ℝ) / 2 := le_trans (by exact_mod_cast h7) hd
  have h8 := pdist_le_cell (Lib.Misc.K_b_pos K) p.1.1.1 q.1.1.1
  have h9 := Lib.LatticeSym.pdist_triangle q₁.1.1.1 p.1.1.1 q.1.1.1
  rw [Lib.LatticeSym.pdist_comm' q₁.1.1.1 p.1.1.1] at h9
  have h8' : (pdist p.1.1.1 q.1.1.1 : ℝ) ≤ K.b * pdist (cellZ K.b p.1.1.1) (cellZ K.b q.1.1.1) + K.b := by exact_mod_cast h8
  have h9' : (pdist q₁.1.1.1 q.1.1.1 : ℝ) ≤ pdist p.1.1.1 q₁.1.1.1 + pdist p.1.1.1 q.1.1.1 := by exact_mod_cast h9
  have h6' : (K.b : ℝ) * Lc ≤ pdist q₁.1.1.1 q.1.1.1 := by
    have : ((Lf : ℕ) : ℝ) ≤ pdist q₁.1.1.1 q.1.1.1 := by exact_mod_cast h6
    rw [hL] at this; push_cast at this; exact this
  have hb : (1 : ℝ) ≤ K.b := by exact_mod_cast Lib.Misc.K_b_pos K
  change _ ≤ (pdist p.1.1.1 q₁.1.1.1 : ℝ)
  have h10 := mul_le_mul_of_nonneg_left h7' (by linarith : (0 : ℝ) ≤ K.b)
  have h11 : (K.b : ℝ) * ((Lc : ℝ) / 2 - 1) ≤ pdist p.1.1.1 q₁.1.1.1 := by linarith
  rcases le_or_gt 0 ((Lc : ℝ) / 2 - 1) with h12 | h12
  · nlinarith
  · exact h12.le.trans (Nat.cast_nonneg _)

/-- The constant of the comparison. -/
def cCmp (K : Construction N ε) (W : LocalTerms N c Cj) (D : Lib.Critical.JetC K h) (A : CP) (δ : ℝ) (Kb : ℕ → ℝ) (n : ℕ) : ℝ :=
  max (cCm (fun k => max (MO K W D A k) 0) Kb (CO K W D A) (max (cPr K W D A) 0) A.ρB δ n * Real.exp (lO K W D A))
    (4 * 2 ^ n / lO K W D A)

theorem exp_form {l a C₂ Q L' : ℝ} (n : ℕ) (hl : 0 < l) (hQ : 0 ≤ Q) (hL : 0 ≤ L') (ha : l / 2 * (L' / 2 - 1) ≤ a)
    (h1 : Q * Real.exp l ≤ C₂) (h2 : 4 * 2 ^ n / l ≤ C₂) :
    Q * Real.exp (-(a / 2 ^ n)) ≤ C₂ * Real.exp (-(L' / C₂)) := by
  have hp : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hp0 : (0 : ℝ) < 2 ^ n := by positivity
  have hC : 0 < C₂ := lt_of_lt_of_le (by positivity) h2
  have h3 : L' / C₂ ≤ L' * l / (4 * 2 ^ n) := by
    rw [div_le_div_iff₀ hC (by positivity)]
    have : 4 * 2 ^ n ≤ C₂ * l := (div_le_iff₀ hl).1 h2
    nlinarith
  have h4 : L' * l / (4 * 2 ^ n) - l ≤ a / 2 ^ n := by
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    have : (a / 2 ^ n + l) * (4 * 2 ^ n) = 4 * a + 4 * l * 2 ^ n := by field_simp
    rw [this]
    nlinarith
  calc Q * Real.exp (-(a / 2 ^ n)) ≤ Q * Real.exp (l + -(L' / C₂)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hQ
    _ = Q * Real.exp l * Real.exp (-(L' / C₂)) := by rw [Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

/-- One function. -/
theorem cmp_one {hL : (Lf : ℕ) = K.b * Lc} {A : CP}
    (hcO : 0 ≤ CO K W0.toLocalTerms D A) (hl : 0 < lO K W0.toLocalTerms D A) (hρ : 0 ≤ A.ρB) (hc : Chart N A.ρB δ Kb)
    {e₀ e₁ : Link ℤ} {e₀' e₁' : Link (Torus Lf)} {FZ : lp (fun _ : Link ℤ => Lie N) ∞ → ℝ}
    {FT : lp (fun _ : Link (Torus Lc) => Lie N) ∞ → ℝ}
    (hZ : Ob (Lib.Critical.LZ K) A.ρB (fun k => max (MO K W0.toLocalTerms D A k) 0) (CO K W0.toLocalTerms D A)
      (lO K W0.toLocalTerms D A) e₀ e₁ FZ)
    (hT : Ob (Lib.Critical.LT K Lc Lf hL) A.ρB (fun k => max (MO K W0.toLocalTerms D A k) 0) (CO K W0.toLocalTerms D A)
      (lO K W0.toLocalTerms D A) e₀' e₁' FT)
    (hper : ∀ B, ‖B‖ < A.ρB → |FZ (pull ℝ (covT hL).pc B) - FT B| ≤ max (cPr K W0.toLocalTerms D A) 0 *
      Real.exp (-(lO K W0.toLocalTerms D A / 2 * max 0 ((Lc : ℝ) / 2 - 1))))
    {𝓕Z : Field ℤ (SU N) → ℝ} {𝓕T : Field (Torus Lc) (SU N) → ℝ} (hr0 : 0 < r')
    (hFZ : ∀ V, (∀ f, absSU (V f) ≤ r') → 𝓕Z V = FZ (Lib.Critical.logC V)) (hFT : ∀ V, (∀ f, absSU (V f) ≤ r') → 𝓕T V = FT (Lib.Critical.logC V))
    {n : ℕ} (fs : Fin n → Link ℤ) (Ys : Fin n → Lie N) (hY : ∀ i, ‖Ys i‖ ≤ 1) {m : ℕ} (xs : Fin m → Pt ℤ) {i : Fin m}
    (hi : xs i = cellZ K.b e₀.1) (hd : (ptDiam (Fin.append xs fun i => (fs i).1) : ℝ) ≤ (Lc : ℝ) / 2) :
    |dirDeriv (coarseChart 𝓕Z 1) 0 fs Ys - dirDeriv (coarseChart 𝓕T 1) 0 (fun i => projLink Lc (fs i)) Ys| ≤
      cCmp K W0.toLocalTerms D A δ Kb n * Real.exp (-((Lc : ℝ) / cCmp K W0.toLocalTerms D A δ Kb n)) := by
  have hLc : (0 : ℝ) ≤ (Lc : ℝ) := Nat.cast_nonneg _
  have h1 := cmp_bound h (covT hL) hZ hT hcO (le_max_right _ _) hl.le hρ hc hper hr0 hFZ hFT fs Ys hY
    (Y := (Lc : ℝ) / 2) (fun f j => far_slots xs fs hi hd f j) (mul_nonneg (half_pos hl).le (le_max_left _ _)) (by
      have h2 : max 0 ((Lc : ℝ) / 2 - 1) ≤ (Lc : ℝ) / 2 := max_le (by positivity) (by linarith)
      have h3 : 0 ≤ max 0 ((Lc : ℝ) / 2 - 1) := le_max_left _ _
      nlinarith)
  refine h1.trans (exp_form n hl (cCm_nonneg _ _ hcO (le_max_right _ _) hρ hc.pos n) hLc
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (half_pos hl).le) (le_max_left _ _) (le_max_right _ _))

/-- The critical fields agree under the projection. -/
theorem solA_per {hL : (Lf : ℕ) = K.b * Lc} {A : CP} {Γ : Lib.Critical.FE (Lib.Critical.LZ K).Fr (Lie N) →L[ℝ] Lib.Critical.FE (Lib.Critical.LZ K).Fr (Lie N)}
    {Γ' : Lib.Critical.FE (Lib.Critical.LT K Lc Lf hL).Fr (Lie N) →L[ℝ] Lib.Critical.FE (Lib.Critical.LT K Lc Lf hL).Fr (Lie N)} {W : LocalTerms N c Cj}
    {Ψ : Field ℤ (SU N) → Field ℤ (SU N) → Field ℤ (SU N) → ℝ}
    {Ψ' : Field (Torus Lc) (SU N) → Field (Torus Lf) (SU N) → Field (Torus Lf) (SU N) → ℝ}
    (P : Pack K W D (Lib.Critical.LZ K) A.Sd A.G A.cM A.r A.ρB Γ Ψ) (P' : Pack K W D (Lib.Critical.LT K Lc Lf hL) A.Sd A.G A.cM A.r A.ρB Γ' Ψ')
    (α : LieIdx N) (e : Link ℤ) {B : lp (fun _ : Link (Torus Lc) => Lie N) ∞} (hB : ‖B‖ < A.ρB) :
    solA P α e (pull ℝ (covT hL).pc B) = solA P' α (projLink Lf e) B := by
  unfold solA
  rw [(covT hL).sol_per P P' hB]
  congr 1
  by_cases ht : (Lib.Critical.LZ K).tree e
  · exact ((Lib.Critical.LZ K).extF_tree _ ht).trans ((Lib.Critical.LT K Lc Lf hL).extF_tree _ (((covT hL).tree e).1 ht)).symm
  · have ht' : ¬ (Lib.Critical.LT K Lc Lf hL).tree (projLink Lf e) := fun h0 => ht (((covT hL).tree e).2 h0)
    exact ((Lib.Critical.LZ K).extF_free _ ⟨e, ht⟩).trans ((Lib.Critical.LT K Lc Lf hL).extF_free _ ⟨_, ht'⟩).symm

/-- **The comparison.** -/
theorem compare_of {Γ : Lib.Critical.FE (Lib.Critical.LZ K).Fr (Lie N) →L[ℝ] Lib.Critical.FE (Lib.Critical.LZ K).Fr (Lie N)} (P : PZ K W0 D G cM r ρB Γ)
    (F : FlatW (Lib.Critical.LZ K) G l₀ Γ)
    (hT : ∀ (Lc Lf : ℕ+) (hL : (Lf : ℕ) = K.b * Lc), ∃ Γ', PT K W0 D G cM r ρB Lc Lf hL Γ' ∧ FlatW (Lib.Critical.LT K Lc Lf hL) G l₀ Γ')
    (hc : Chart N ρB δ Kb) (hr0 : 0 < r') (hrB : 4 * r' ≤ ρB) (n : ℕ) :
    CritCoeff.Compare K W0 r r' n (cCmp K W0.toLocalTerms D (AZ G cM r ρB l₀) δ Kb n) := by
  intro Ustar Cst Lst hF Lc Lf hL UstarT hFT fs Ys hY
  obtain ⟨Γ', P', F'⟩ := hT Lc Lf hL
  have f1 := fun V hV => fam_Z (l₀ := l₀) P hr0.le hrB hF (V := V) hV
  have f2 := fun V hV => fam_T (l₀ := l₀) P' hr0.le hrB hFT (V := V) hV
  have hC := Pack.CO_nonneg (A := AZ G cM r ρB l₀) P
  have hl := Pack.lO_pos (A := AZ G cM r ρB l₀) P F
  have hρ := P.hr.ρB_pos.le
  refine ⟨fun e α hd => ?_, fun p p' s s' hs hs' hd => ?_⟩
  · refine cmp_one (A := AZ G cM r ρB l₀) (hL := hL) hC hl hρ hc (ob_solA (A := AZ G cM r ρB l₀) P F α e)
      (ob_solA (A := AZ G cM r ρB l₀) P' F' α (projLink Lf e)) (fun B hB => ?_) hr0 (fun V hV => (f1 V hV).1 e α)
      (fun V hV => (f2 V hV).1 _ α) fs Ys hY _ (i := 0) rfl hd
    rw [solA_per (A := AZ G cM r ρB l₀) P P' α e hB, sub_self, abs_zero]
    exact mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
  · obtain rfl : s = (covT hL).pL p := Subtype.ext hs
    obtain rfl : s' = (covT hL).pL p' := Subtype.ext hs'
    obtain ⟨o1, o2, o3⟩ := ob_HCL (A := AZ G cM r ρB l₀) P F p p'
    obtain ⟨o1', o2', o3'⟩ := ob_HCL (A := AZ G cM r ρB l₀) P' F' ((covT hL).pL p) ((covT hL).pL p')
    have hp := fun B hB => CovL.obs_per (A := AZ G cM r ρB l₀) (covT hL) P P' F (B := B) hB (p := p) (q := p')
      (X := max 0 ((Lc : ℝ) / 2 - 1)) (fun q₁ h1 h2 => far_free hL fs hd h1 h2)
    have hm := mul_le_mul_of_nonneg_right (le_max_left (cPr K W0.toLocalTerms D (AZ G cM r ρB l₀)) 0)
      (Real.exp_pos (-(lO K W0.toLocalTerms D (AZ G cM r ρB l₀) / 2 * max 0 ((Lc : ℝ) / 2 - 1)))).le
    refine ⟨?_, ?_, ?_⟩
    · exact cmp_one (A := AZ G cM r ρB l₀) (hL := hL) hC hl hρ hc o1 o1' (fun B hB => (hp B hB).1.trans hm) hr0
        (fun V hV => ((f1 V hV).2 p p').1) (fun V hV => ((f2 V hV).2 _ _).1) fs Ys hY _ (i := 0) rfl hd
    · exact cmp_one (A := AZ G cM r ρB l₀) (hL := hL) hC hl hρ hc o2 o2' (fun B hB => (hp B hB).2.1.trans hm) hr0
        (fun V hV => ((f1 V hV).2 p p').2.1) (fun V hV => ((f2 V hV).2 _ _).2.1) fs Ys hY _ (i := 0) rfl hd
    · exact cmp_one (A := AZ G cM r ρB l₀) (hL := hL) hC hl hρ hc o3 o3' (fun B hB => (hp B hB).2.2.trans hm) hr0
        (fun V hV => ((f1 V hV).2 p p').2.2) (fun V hV => ((f2 V hV).2 _ _).2.2) fs Ys hY _ (i := 0) rfl hd

end YMFlow.M2.Proofs.CritCoeff
