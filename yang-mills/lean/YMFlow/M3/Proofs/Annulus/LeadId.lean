module

public import YMFlow.M3.Proofs.Annulus.Slots
public import YMFlow.M3.Proofs.Annulus.Piece

/-!
# l.annulus, helper: the leading term with continuum lines, one offset per vertex (B:988-992)

For lines `L_c(t, y)` given for all `t` (line data `FAof`: their coefficients in `t`), the product `gL` of the
shifted lines is `tT` of the product at fixed `t` (`gL_FAof`); for offsets `s e` at the slot `b₁` of the first
vertex and `s' e'` at the slot `b₂` of the second, `lead` is `[t²]` of the product of the lines with `e·D⁽¹⁾`
at `b₁` and `e'·D⁽²⁾` at `b₂` (`lead_single`): `mix` commutes with `[t²]` and x.lineframe (iii) at fixed `t`.
-/

@[expose] public section

noncomputable section

open Finset
open scoped ContDiff
open YMFlow.Lib.Ward (T3 tT tT_mul tT_sum tT_apply)

namespace YMFlow.M3.Proofs.Annulus

variable {N : ℕ}

/-- The line data of lines given for all `t`: their coefficients in `t`. -/
def FAof (Lf : ℝ → (Dir → ℝ) → Fin 3 → MatLine N) : LineDataD N :=
  fun i i' b R w γ ρ => tT (fun t => Lf R w.1 b t i i' w.2 γ ρ)

/-- The product of the three lines in the frames of the centres at one `t`. -/
def Hq (X : Lie N) (Lf : ℝ → (Dir → ℝ) → Fin 3 → MatLine N) (R : ℝ) (δ : D3 × D3) (q r : Fin 3 → LieIdx N)
    (t : ℝ) (p : Sp3) : ℝ :=
  ∏ c, ∑ γ, (NormedSpace.exp (phaseF c p • zfrak X t) : LieEnd N) (q c) γ *
    Lf R p.1 c t (dirs δ.1 c) (dirs δ.2 c) (legMap c p).2 γ (r c)

variable (X : Lie N) (Lf : ℝ → (Dir → ℝ) → Fin 3 → MatLine N) (R : ℝ) (δ : D3 × D3) (q r : Fin 3 → LieIdx N)

lemma gL_FAof (p : Sp3) (hL : ∀ c i i' α β y, ContDiff ℝ 2 (fun t => Lf R p.1 c t i i' y α β)) :
    gL X (Fd (FAof Lf) δ) q r R p = tT (fun t => Hq X Lf R δ q r t p) := by
  have hc : ∀ c γ, ContDiff ℝ 2 (fun t => (NormedSpace.exp (phaseF c p • zfrak X t) : LieEnd N) (q c) γ *
      Lf R p.1 c t (dirs δ.1 c) (dirs δ.2 c) (legMap c p).2 γ (r c)) := fun c γ =>
    (cd_expz X _ _ _).mul (hL _ _ _ _ _ _)
  unfold Hq
  rw [tT_prod3 fun c => ContDiff.sum fun γ _ => hc c γ]
  unfold gL
  refine prod_congr rfl fun c _ => ?_
  rw [tT_sum _ _ fun γ => (hc c γ).contDiffAt]
  refine sum_congr rfl fun γ _ => ?_
  rw [tT_mul (cd_expz X _ _ _).contDiffAt (hL _ _ _ _ _ _).contDiffAt, tT_exp]
  rfl

/-- The shifted lines at the offsets `s • single b₁ e`, `s' • single b₂ e'`. -/
lemma Hq_single (t : ℝ) (b₁ b₂ : Fin 3) (e e' x : Dir → ℝ) (s s' : ℝ) :
    Hq X Lf R δ q r t (x, s • (Pi.single b₁ e : Fin 3 → Dir → ℝ), s' • (Pi.single b₂ e' : Fin 3 → Dir → ℝ)) =
      ∏ c, shL X t (fun c => Lf R x c t (dirs δ.1 c) (dirs δ.2 c)) b₁ b₂ e e' x q r c s s' := by
  unfold Hq
  refine prod_congr rfl fun c _ => ?_
  rw [shL, shift_eq, Matrix.mul_apply]
  rfl

lemma cd_Hq_single (b₁ b₂ : Fin 3) (e e' x : Dir → ℝ)
    (hL : ∀ c i i' α β, ContDiff ℝ ∞ (fun z : ℝ × (Dir → ℝ) => Lf R x c z.1 i i' z.2 α β)) :
    ContDiff ℝ ∞ (fun v : ℝ × ℝ × ℝ => Hq X Lf R δ q r v.1
      (x, v.2.1 • (Pi.single b₁ e : Fin 3 → Dir → ℝ), v.2.2 • (Pi.single b₂ e' : Fin 3 → Dir → ℝ))) := by
  have hp : ContDiff ℝ ∞ (fun v : ℝ × ℝ × ℝ =>
      ((x, v.2.1 • (Pi.single b₁ e : Fin 3 → Dir → ℝ), v.2.2 • (Pi.single b₂ e' : Fin 3 → Dir → ℝ)) : Sp3)) := by
    fun_prop
  have hE : ∀ a b : LieIdx N, ContDiff ℝ ∞ (fun τ : ℝ => YMFlow.Lib.SUChart.ex (adMat X) τ a b) := fun a b => by
    simpa using YMFlow.Lib.Taylor.contDiff_ex_entry (adMat X) 1 a b (n := ∞)
  unfold Hq
  refine contDiff_prod fun c _ => ContDiff.sum fun γ _ => ContDiff.mul ?_ ?_
  · have e1 : ∀ v : ℝ × ℝ × ℝ, (NormedSpace.exp (phaseF c ((x, v.2.1 • (Pi.single b₁ e : Fin 3 → Dir → ℝ),
        v.2.2 • (Pi.single b₂ e' : Fin 3 → Dir → ℝ)) : Sp3) • zfrak X v.1) : LieEnd N) (q c) γ =
        YMFlow.Lib.SUChart.ex (adMat X) (phaseF c ((x, v.2.1 • (Pi.single b₁ e : Fin 3 → Dir → ℝ),
          v.2.2 • (Pi.single b₂ e' : Fin 3 → Dir → ℝ)) : Sp3) * v.1) (q c) γ := fun v => by
      simp only [YMFlow.Lib.SUChart.ex, zfrak, smul_smul]
    simp only [e1]
    exact (hE _ _).comp (((cd_phaseF c).comp hp).mul contDiff_fst)
  · exact (hL c _ _ _ _).comp (contDiff_fst.prodMk (contDiff_snd.comp ((legMap c).contDiff.comp hp)))

/-- The slot values at one `t` are smooth in `t`. -/
lemma cd_slots (hLF : M3.LineFrame.Stmt N) (b₁ b₂ : Fin 3) (e e' x : Dir → ℝ)
    (hL : ∀ c i i' α β, ContDiff ℝ ∞ (fun z : ℝ × (Dir → ℝ) => Lf R x c z.1 i i' z.2 α β)) :
    ContDiff ℝ ∞ (fun t => ∏ c, slotV X t (fun c => Lf R x c t (dirs δ.1 c) (dirs δ.2 c)) b₁ b₂ e e' x c
      (q c) (r c)) := by
  have h := cd_mix_t (cd_Hq_single X Lf R δ q r b₁ b₂ e e' x hL)
  convert h using 1
  funext t
  simp only [Hq_single]
  exact (mix_slots hLF X t _ (fun c α β => (hL c _ _ α β).comp (contDiff_const.prodMk contDiff_id)) e e' x q r
    b₁ b₂).symm

/-- **The leading term at single offsets.** If `g(x, U, U') = c₀ [t²]gL(FAof)` for small offsets along
`(single b₁ e, single b₂ e')`, then `lead g x (single b₁ e) (single b₂ e')` is `c₀[t²]` of the product of the lines
with `e·D⁽¹⁾` at `b₁` and `e'·D⁽²⁾` at `b₂`. -/
theorem lead_single (hLF : M3.LineFrame.Stmt N) {g : Sp3 → ℝ} (hg : ContDiff ℝ 3 g) (b₁ b₂ : Fin 3)
    (e e' x : Dir → ℝ) (c₀ : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hagree : ∀ s s', |s| < ε → |s'| < ε →
      g (x, s • (Pi.single b₁ e : Fin 3 → Dir → ℝ), s' • (Pi.single b₂ e' : Fin 3 → Dir → ℝ)) =
        c₀ * gL X (Fd (FAof Lf) δ) q r R
          (x, s • (Pi.single b₁ e : Fin 3 → Dir → ℝ), s' • (Pi.single b₂ e' : Fin 3 → Dir → ℝ)) 2)
    (hL : ∀ c i i' α β, ContDiff ℝ ∞ (fun z : ℝ × (Dir → ℝ) => Lf R x c z.1 i i' z.2 α β)) :
    lead g x (Pi.single b₁ e) (Pi.single b₂ e') =
      c₀ * taylorCoeff 2 (fun t => ∏ c, slotV X t (fun c => Lf R x c t (dirs δ.1 c) (dirs δ.2 c)) b₁ b₂ e e' x c
        (q c) (r c)) := by
  have hL2 : ∀ c i i' α β y, ContDiff ℝ 2 (fun t => Lf R x c t i i' y α β) := fun c i i' α β y =>
    ((hL c i i' α β).comp (contDiff_id.prodMk contDiff_const)).of_le (WithTop.coe_le_coe.2 le_top)
  rw [lead_eq_mix hg, mix_congr hε hagree, mix_const_mul]
  congr 1
  have e1 : ∀ s s' : ℝ, gL X (Fd (FAof Lf) δ) q r R
      (x, s • (Pi.single b₁ e : Fin 3 → Dir → ℝ), s' • (Pi.single b₂ e' : Fin 3 → Dir → ℝ)) 2 =
      taylorCoeff 2 (fun t => Hq X Lf R δ q r t
        (x, s • (Pi.single b₁ e : Fin 3 → Dir → ℝ), s' • (Pi.single b₂ e' : Fin 3 → Dir → ℝ))) := fun s s' => by
    rw [gL_FAof X Lf R δ q r _ hL2, tT_apply]; rfl
  simp only [e1]
  rw [mix_taylorCoeff_two (F := fun v : ℝ × ℝ × ℝ => Hq X Lf R δ q r v.1
      (x, v.2.1 • (Pi.single b₁ e : Fin 3 → Dir → ℝ), v.2.2 • (Pi.single b₂ e' : Fin 3 → Dir → ℝ)))
    (cd_Hq_single X Lf R δ q r b₁ b₂ e e' x hL)]
  congr 1
  funext t
  simp only [Hq_single]
  exact mix_slots hLF X t _ (fun c α β => (hL c _ _ α β).comp (contDiff_const.prodMk contDiff_id)) e e' x q r b₁ b₂

end YMFlow.M3.Proofs.Annulus
