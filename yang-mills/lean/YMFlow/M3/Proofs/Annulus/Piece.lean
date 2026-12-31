module

public import YMFlow.M3.Proofs.Annulus.Reindex
public import YMFlow.M3.Proofs.Annulus.GFun
public import YMFlow.M3.Proofs.Annulus.PieceEst
public import YMFlow.Lib.Taylor.Taylor21
public import YMFlow.Lib.Taylor.Taylor25

/-!
# l.annulus, helper: the lattice lines of a piece and the smooth function (B:976-984)

For a configuration `w = (δ, (s, s'), v)` of a piece (`Reindex.piece_tsum`): the point `pOf w = (x, U, U')` (separation
of the centres, offsets of the slots), the displacements `z_b = x + U_b - U'_b`, the phases `φ_b`. If the lattice
lines agree on `OL R` with line data `F` (`AgreeR`), then `cutF·lineP = gF` at `pOf w` (`cut_lineP`).
-/

@[expose] public section

noncomputable section

open Set Filter Topology

namespace YMFlow.M3.Proofs.Annulus

open YMFlow.Lib.Ward

variable {N : ℕ}

/-- The centre of a shape. -/
def cen (δ : D3) (s : Pt ℤ × Pt ℤ) : Dir → ℝ := centre3 (shp δ s)

/-- The offsets of the slots of a shape from its centre. -/
def offE (δ : D3) (s : Pt ℤ × Pt ℤ) : Fin 3 → Dir → ℝ := fun b => midpt (shp δ s b) - cen δ s

/-- The configurations of a piece. -/
abbrev WCfg : Type := (D3 × D3) × ((Pt ℤ × Pt ℤ) × (Pt ℤ × Pt ℤ)) × Pt ℤ

/-- The point `(x, U, U')` of a configuration. -/
def pOf (w : WCfg) : Sp3 := (sepL (cfgOf w), offE w.1.1 w.2.1.1, offE w.1.2 w.2.1.2)

lemma pOf_fst (w : WCfg) : (pOf w).1 = ptR w.2.2 + (cen w.1.1 w.2.1.1 - cen w.1.2 w.2.1.2) := sepL_cfgOf w

lemma midpt_lnkF (w : WCfg) (b : Fin 3) :
    midpt (lnkF (cfgOf w) b) = midpt (shp w.1.2 w.2.1.2 b) - ptR w.2.2 := by
  rw [lnkF_cfgOf, YMFlow.Lib.Taylor.midpt_shL_Ward]
  have h : ptR (-w.2.2) = -ptR w.2.2 := by funext i; simp [ptR]
  rw [h, sub_eq_add_neg]

lemma centre3_lnkF (w : WCfg) : centre3 (lnkF (cfgOf w)) = cen w.1.2 w.2.1.2 - ptR w.2.2 := by
  rw [lnkF_cfgOf, YMFlow.Lib.Ward.centre3_shL]
  have h : ptR (-w.2.2) = -ptR w.2.2 := by funext i; simp [ptR]
  rw [h, sub_eq_add_neg]; rfl

lemma disp_eq (w : WCfg) (b : Fin 3) :
    midpt (lnkE (cfgOf w) b) - midpt (lnkF (cfgOf w) b) = (pOf w).1 + (pOf w).2.1 b - (pOf w).2.2 b := by
  rw [pOf_fst, midpt_lnkF, lnkE_cfgOf]
  simp only [pOf, offE]
  abel

lemma phase_eq (w : WCfg) (b : Fin 3) :
    phase (centre3 (lnkE (cfgOf w)) - centre3 (lnkF (cfgOf w))) (midpt (lnkE (cfgOf w) b) - centre3 (lnkE (cfgOf w)))
      (midpt (lnkF (cfgOf w) b) - centre3 (lnkF (cfgOf w))) = phaseF b (pOf w) := by
  simp only [phaseF, pOf]
  congr 1
  · rw [midpt_lnkF, centre3_lnkF, offE]; abel

/-- The coefficients of the phases: `tT exp(φ𝔷)_{qγ} = phT`. -/
lemma tT_exp (X : Lie N) (φ : ℝ) (q γ : LieIdx N) :
    tT (fun t => (NormedSpace.exp (φ • zfrak X t) : LieEnd N) q γ) =
      T3.mk fun n => (adMat X ^ (n : ℕ)) q γ / ((n : ℕ).factorial : ℝ) * φ ^ (n : ℕ) := by
  refine T3.ext fun n => ?_
  rw [tT_apply, T3.mk_apply]
  have e : (fun t => (NormedSpace.exp (φ • zfrak X t) : LieEnd N) q γ) =
      fun t => YMFlow.Lib.SUChart.ex (adMat X) (φ * t) q γ := by
    funext t; simp only [zfrak, YMFlow.Lib.SUChart.ex, smul_smul]
  rw [e, YMFlow.Lib.Taylor.taylorCoeff_ex_entry]
  ring

lemma lineH_eq (X : Lie N) (G : Fin 3 → TKer N (Link ℤ) (Link ℤ)) (q r : Fin 3 → LieIdx N) (w : WCfg) :
    lineH X G (lnkE (cfgOf w)) (lnkF (cfgOf w)) q r =
      ∏ b, ∑ γ, phT X b (q b) γ (pOf w) *
        tT (fun t => (G b).frame X linkSites linkSites t (lnkE (cfgOf w) b) (lnkF (cfgOf w) b) γ (r b)) := by
  unfold lineH
  refine Finset.prod_congr rfl fun b _ => Finset.sum_congr rfl fun γ _ => ?_
  rw [phase_eq, tT_exp]; rfl

/-- The directions of the slots of a shape. -/
def dirs (δ : D3) : Fin 3 → Dir := ![δ.1, δ.2.1, δ.2.2]

lemma shp_dir (δ : D3) (s : Pt ℤ × Pt ℤ) (b : Fin 3) : (shp δ s b).2 = dirs δ b := by
  fin_cases b <;> rfl

lemma lnkE_dir (w : WCfg) (b : Fin 3) : (lnkE (cfgOf w) b).2 = dirs w.1.1 b := by
  rw [lnkE_cfgOf, shp_dir]

lemma lnkF_dir (w : WCfg) (b : Fin 3) : (lnkF (cfgOf w) b).2 = dirs w.1.2 b := by
  rw [lnkF_cfgOf]; exact shp_dir _ _ b

/-- Line data depending on the directions of the two ends. -/
abbrev LineDataD (N : ℕ) : Type := Dir → Dir → LineData N

/-- The line data of the shapes `δ`. -/
def Fd (F : LineDataD N) (δ : D3 × D3) : LineData N := fun b => F (dirs δ.1 b) (dirs δ.2 b) b

/-- **The lattice lines agree with the line data on the region of a line.** -/
def AgreeR (X : Lie N) (R : ℝ) (G : (Dir → ℝ) → Fin 3 → TKer N (Link ℤ) (Link ℤ)) (F : LineDataD N) : Prop :=
  ∀ (x : Dir → ℝ) (b : Fin 3) (e f : Link ℤ) (γ ρ : LieIdx N), (x, midpt e - midpt f) ∈ OL R →
    tT (fun t => (G x b).frame X linkSites linkSites t e f γ ρ) = F e.2 f.2 b R (x, midpt e - midpt f) γ ρ

/-- **The lattice lines after the cutoff are the smooth function.** -/
theorem cut_lineP {χ : ℝ → ℝ} (hχ : IsCutoff χ) {X : Lie N} {R : ℝ} (hR : 0 < R) {ψ : (Dir → ℝ) → ℝ}
    {G : (Dir → ℝ) → Fin 3 → TKer N (Link ℤ) (Link ℤ)} {F : LineDataD N} (hA : AgreeR X R G F)
    (q r : Fin 3 → LieIdx N) (n : Fin 3) (w : WCfg) :
    cutF χ R (pOf w) * lineP X ψ G q r n w = gF χ (fun _ => ψ) X (Fd F w.1) q r n R (pOf w) := by
  by_cases h0 : cutF χ R (pOf w) = 0
  · simp only [gF, h0, zero_mul]
  have hmem : pOf w ∈ ORg R := tsupport_cutF hχ hR (subset_tsupport _ h0)
  have hl : ∀ b γ, tT (fun t => (G (sepL (cfgOf w)) b).frame X linkSites linkSites t (lnkE (cfgOf w) b)
      (lnkF (cfgOf w) b) γ (r b)) = Fd F w.1 b R (legMap b (pOf w)) γ (r b) := by
    intro b γ
    have hO := legMap_mem hR hmem b
    rw [legMap_apply, ← disp_eq] at hO ⊢
    rw [hA (sepL (cfgOf w)) b _ _ γ (r b) hO, lnkE_dir, lnkF_dir]
    rfl
  have e1 : lineH X (G (sepL (cfgOf w))) (lnkE (cfgOf w)) (lnkF (cfgOf w)) q r =
      ∏ b, ∑ γ, phT X b (q b) γ (pOf w) * Fd F w.1 b R (legMap b (pOf w)) γ (r b) := by
    rw [lineH_eq]
    exact Finset.prod_congr rfl fun b _ => Finset.sum_congr rfl fun γ _ => by rw [hl b γ]
  simp only [lineP, gF, gL]
  rw [e1, ← mul_assoc]
  rfl

end YMFlow.M3.Proofs.Annulus
