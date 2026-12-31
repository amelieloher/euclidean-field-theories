module

public import YMFlow.M2.Proofs.CritCoeff.Inst.TObs
public import YMFlow.M2.Proofs.CritCoeff.Inst.GeoC
public import YMFlow.M2.Proofs.CritCoeff.Lat.Coeff
public import YMFlow.Lib.Critical.Critical01
public import YMFlow.Lib.Critical.Critical03
public import YMFlow.Lib.Critical.Critical06
public import YMFlow.Lib.Resolvent.Resolvent05

/-!
# The bounds of the coefficients

`boundZ_of` and `boundT_of`: the clauses `BoundZ`, `BoundT`, with constants which do not depend on the torus.
-/

@[expose] public section

noncomputable section

open scoped ENNReal Topology

namespace YMFlow.M2.Proofs.CritCoeff

variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {c : ℝ} {Cj : ℕ → ℝ} {K : Construction N ε} {h : Lib.Critical.SUFacts N c₁}

/-- The constants of the coefficients of order `n`. -/
def cBnd (K : Construction N ε) (W : LocalTerms N c Cj) (D : Lib.Critical.JetC K h) (A : CP) (δ : ℝ) (Kb : ℕ → ℝ) (n : ℕ) : ℝ :=
  cCf (fun k => max (MO K W D A k) 0) Kb (CO K W D A) A.ρB δ (lO K W D A) 0 n

section Gen

variable {R Rc : Type} [CommRing R] [CommRing Rc] [DecidableEq R] [DecidableEq Rc] [CoordAbs Rc] {W : LocalTerms N c Cj}
  {D : Lib.Critical.JetC K h} {L : Lib.Critical.Lat R Rc} {A : CP} {δ r' : ℝ} {Kb : ℕ → ℝ}
  {Γ : Lib.Critical.FE L.Fr (Lie N) →L[ℝ] Lib.Critical.FE L.Fr (Lie N)} {Ψ : Field Rc (SU N) → Field R (SU N) → Field R (SU N) → ℝ}

/-- One function: the anchors are cells of the two links. -/
theorem bound_one (P : Pack K W D L A.Sd A.G A.cM A.r A.ρB Γ Ψ) (F : FlatW L A.G A.l₀ Γ) (hc : Chart N A.ρB δ Kb)
    (hδ : δ < c₁) (hr : r' ≤ δ) (hpd : Lib.Resolvent.PDist fun x y : Pt Rc => (pdist x y : ℝ)) {cell : Pt R → Pt Rc}
    (hcell : ∀ e₀ e₁ : Link R, (pdist (cell e₀.1) (cell e₁.1) : ℝ) ≤ L.d e₀ e₁)
    (hco : ∀ (e₀ : Link R) (f : Link Rc), (pdist (cell e₀.1) f.1 : ℝ) ≤ L.d e₀ (L.rdQ f lk1)) {e₀ e₁ : Link R}
    {f : lp (fun _ : Link Rc => Lie N) ∞ → ℝ}
    (hf : Ob L A.ρB (fun k => max (MO K W D A k) 0) (CO K W D A) (lO K W D A) e₀ e₁ f) {𝓕 : Field Rc (SU N) → ℝ}
    (h𝓕 : ∀ V, (∀ f, absSU (V f) ≤ r') → 𝓕 V = f (Lib.Critical.logC V)) {V₀ : Field Rc (SU N)} (hV : ∀ f, absSU (V₀ f) < r')
    {m : ℕ} (hm : 0 < m) (xs : Fin m → Pt Rc) (hxs : ∀ j, xs j = cell e₀.1 ∨ xs j = cell e₁.1) (n : ℕ) :
    CoeffBound (coarseChart 𝓕 V₀) 0 xs n (lO K W D A / 2 ^ n / 2) (cBnd K W D A δ Kb n) := by
  refine coeff_bound h hf P.CO_nonneg (P.lO_pos F).le P.hr.ρB_pos.le hc hδ hpd hr h𝓕 hV (cell e₀.1) hm xs (fun j => ?_)
    (fun f => by rw [add_zero]; exact hco e₀ f) n
  rw [add_zero]
  rcases hxs j with h0 | h0
  · rw [h0, hpd.self]; exact L.pd.nonneg _ _
  · rw [h0]; exact hcell e₀ e₁

end Gen

variable {W0 : LocalAction N c Cj} {D : Lib.Critical.JetC K h} {G cM r ρB l₀ δ r' : ℝ} {Kb : ℕ → ℝ}

theorem fin2_or {α : Type} (a b : α) (j : Fin 2) : ![a, b] j = a ∨ ![a, b] j = b := by
  fin_cases j
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem fin1_or {α : Type} (a : α) (j : Fin 1) : ![a] j = a ∨ ![a] j = a := by
  fin_cases j
  exact Or.inl rfl

/-- **The bounds on `ℤ⁴`.** -/
theorem boundZ_of {Γ : Lib.Critical.FE (Lib.Critical.LZ K).Fr (Lie N) →L[ℝ] Lib.Critical.FE (Lib.Critical.LZ K).Fr (Lie N)} (P : PZ K W0 D G cM r ρB Γ)
    (F : FlatW (Lib.Critical.LZ K) G l₀ Γ) (hc : Chart N ρB δ Kb) (hδ : δ < c₁) (hr0 : 0 ≤ r') (hr : r' ≤ δ) (hrB : 4 * r' ≤ ρB) (n : ℕ) :
    CritCoeff.BoundZ K W0 r r' n (lO K W0.toLocalTerms D (AZ G cM r ρB l₀) / 2 ^ n / 2)
      (cBnd K W0.toLocalTerms D (AZ G cM r ρB l₀) δ Kb n) := by
  intro Ustar Cst Lst hF V₀ hV
  have hfam := fun V hV => fam_Z (l₀ := l₀) P hr0 hrB hF (V := V) hV
  refine ⟨fun e α => ?_, fun p p' => ?_⟩
  · exact bound_one (A := AZ G cM r ρB l₀) P F hc hδ hr pdP_int (cell := cellZ K.b) dist_cell_Z dist_coarse_Z
      (ob_solA (A := AZ G cM r ρB l₀) P F α e) (fun V hV => (hfam V hV).1 e α) hV Nat.one_pos _ (fin1_or _) n
  · obtain ⟨o1, o2, o3⟩ := ob_HCL (A := AZ G cM r ρB l₀) P F p p'
    refine ⟨?_, ?_, ?_⟩
    · exact bound_one (A := AZ G cM r ρB l₀) P F hc hδ hr pdP_int (cell := cellZ K.b) dist_cell_Z dist_coarse_Z
        o1 (fun V hV => ((hfam V hV).2 p p').1) hV Nat.two_pos _ (fin2_or _ _) n
    · exact bound_one (A := AZ G cM r ρB l₀) P F hc hδ hr pdP_int (cell := cellZ K.b) dist_cell_Z dist_coarse_Z
        o2 (fun V hV => ((hfam V hV).2 p p').2.1) hV Nat.two_pos _ (fin2_or _ _) n
    · exact bound_one (A := AZ G cM r ρB l₀) P F hc hδ hr pdP_int (cell := cellZ K.b) dist_cell_Z dist_coarse_Z
        o3 (fun V hV => ((hfam V hV).2 p p').2.2) hV Nat.two_pos _ (fin2_or _ _) n

/-- **The bounds on a torus**, with the same constants. -/
theorem boundT_of {Lc Lf : ℕ+} {hL : (Lf : ℕ) = K.b * Lc}
    {Γ : Lib.Critical.FE (Lib.Critical.LT K Lc Lf hL).Fr (Lie N) →L[ℝ] Lib.Critical.FE (Lib.Critical.LT K Lc Lf hL).Fr (Lie N)} (P : PT K W0 D G cM r ρB Lc Lf hL Γ)
    (F : FlatW (Lib.Critical.LT K Lc Lf hL) G l₀ Γ) (hc : Chart N ρB δ Kb) (hδ : δ < c₁) (hr0 : 0 ≤ r') (hr : r' ≤ δ)
    (hrB : 4 * r' ≤ ρB) (n : ℕ) :
    CritCoeff.BoundT K W0 r r' n (lO K W0.toLocalTerms D (AZ G cM r ρB l₀) / 2 ^ n / 2)
      (cBnd K W0.toLocalTerms D (AZ G cM r ρB l₀) δ Kb n) Lc Lf := by
  intro Ustar hF V₀ hV
  have hfam := fun V hV => fam_T (l₀ := l₀) P hr0 hrB hF (V := V) hV
  refine ⟨fun e α => ?_, fun p p' => ?_⟩
  · exact bound_one (A := AZ G cM r ρB l₀) P F hc hδ hr (pdP_torus Lc) (cell := cellT K.b Lc) (dist_cell_T hL)
      (dist_coarse_T hL) (ob_solA (A := AZ G cM r ρB l₀) P F α e) (fun V hV => (hfam V hV).1 e α) hV Nat.one_pos _
      (fin1_or _) n
  · obtain ⟨o1, o2, o3⟩ := ob_HCL (A := AZ G cM r ρB l₀) P F p p'
    refine ⟨?_, ?_, ?_⟩
    · exact bound_one (A := AZ G cM r ρB l₀) P F hc hδ hr (pdP_torus Lc) (cell := cellT K.b Lc) (dist_cell_T hL)
        (dist_coarse_T hL) o1 (fun V hV => ((hfam V hV).2 p p').1) hV Nat.two_pos _ (fin2_or _ _) n
    · exact bound_one (A := AZ G cM r ρB l₀) P F hc hδ hr (pdP_torus Lc) (cell := cellT K.b Lc) (dist_cell_T hL)
        (dist_coarse_T hL) o2 (fun V hV => ((hfam V hV).2 p p').2.1) hV Nat.two_pos _ (fin2_or _ _) n
    · exact bound_one (A := AZ G cM r ρB l₀) P F hc hδ hr (pdP_torus Lc) (cell := cellT K.b Lc) (dist_cell_T hL)
        (dist_coarse_T hL) o3 (fun V hV => ((hfam V hV).2 p p').2.2) hV Nat.two_pos _ (fin2_or _ _) n

end YMFlow.M2.Proofs.CritCoeff
