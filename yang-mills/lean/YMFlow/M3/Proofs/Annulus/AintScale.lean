module

public import YMFlow.M3.Proofs.Annulus.Lines
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# l.annulus, helper: the scaling of the integrand (B:976-978)

`𝔄_R(Rx) = R⁻⁴𝔄_1(x)` (`Aint_scale`), hence `∫𝔄_R = ∫𝔄_1` (`integral_Aint_eq`): the continuum term of
l.annulus does not depend on `R`.
-/

@[expose] public section

noncomputable section

open Finset

namespace YMFlow.M3.Proofs.Annulus

variable {N : ℕ} {R : ℝ}

/-- A matrix line which scales with the exponent `k`. -/
def MScale (R : ℝ) (k : ℕ) (L L1 : MatLine N) : Prop :=
  ∀ t i j v, v ≠ 0 → L t i j (R • v) = (R ^ k)⁻¹ • L1 (R ^ 2 * t) i j v

/-- A row or column line which scales with the exponent `k`. -/
def VScale (R : ℝ) (k : ℕ) (L L1 : VecLine N) : Prop :=
  ∀ t i v, v ≠ 0 → L t i (R • v) = (R ^ k)⁻¹ • L1 (R ^ 2 * t) i v

lemma Dop1_scale {κ : Type} (X : Lie N) (hR : 0 < R) {k : ℕ} {t : ℝ}
    {f g : (Dir → ℝ) → Matrix (LieIdx N) κ ℝ} (h : ∀ v, v ≠ 0 → f (R • v) = (R ^ k)⁻¹ • g v) (i : Dir)
    {w : Dir → ℝ} (hw : w ≠ 0) : Dop1 X t f i (R • w) = (R ^ (k + 1))⁻¹ • Dop1 X (R ^ 2 * t) g i w := by
  unfold Dop1
  rw [posDeriv_scale hR hw h, h w hw, perpV_smul, YMFlow.Lib.Misc.zfrak_mul]
  have h2 : R ≠ 0 := hR.ne'
  simp only [Pi.smul_apply, smul_eq_mul, smul_sub, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  match_scalars <;> field_simp <;> ring

lemma Dop2_scale {κ : Type} (X : Lie N) (hR : 0 < R) {k : ℕ} {t : ℝ}
    {f g : (Dir → ℝ) → Matrix (LieIdx N) κ ℝ} (h : ∀ v, v ≠ 0 → f (R • v) = (R ^ k)⁻¹ • g v) (i : Dir)
    {w : Dir → ℝ} (hw : w ≠ 0) : Dop2 X t f i (R • w) = (R ^ (k + 1))⁻¹ • Dop2 X (R ^ 2 * t) g i w := by
  unfold Dop2
  rw [posDeriv_scale hR hw h, h w hw, perpV_smul, YMFlow.Lib.Misc.zfrak_mul]
  have h2 : R ≠ 0 := hR.ne'
  simp only [Pi.smul_apply, smul_eq_mul, smul_sub, smul_neg, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  match_scalars <;> field_simp <;> ring

/-- The exponent of the factor `L_b` of (e.vgraph). -/
def vexp (σ : Equiv.Perm (Fin 3)) (b : Fin 3) : ℕ :=
  2 + (if σ b = 0 then 1 else 0) + (if b = 0 then 1 else 0)

lemma vexp_sum (σ : Equiv.Perm (Fin 3)) : vexp σ 0 + vexp σ 1 + vexp σ 2 = 8 := by
  revert σ; unfold vexp; decide

lemma vgraphFactor_scale (X : Lie N) (hR : 0 < R) {G G1 : MatLine N} (hG : MScale R 2 G G1) (b : Fin 3)
    (σ : Equiv.Perm (Fin 3)) (i j i' j' : Dir) (t : ℝ) {x : Dir → ℝ} (hx : x ≠ 0) :
    vgraphFactor X G b σ i j i' j' t (R • x) =
      (R ^ vexp σ b)⁻¹ • vgraphFactor X G1 b σ i j i' j' (R ^ 2 * t) x := by
  have h0 := fun v (hv : v ≠ 0) => hG t (![j, i, j] b) (![j', i', j'] (σ b)) v hv
  unfold vexp vgraphFactor
  dsimp only
  split_ifs <;> first
    | exact Dop1_scale X hR (fun v hv => Dop2_scale X hR h0 i' hv) i hx
    | exact Dop2_scale X hR h0 i' hx
    | exact Dop1_scale X hR h0 i hx
    | exact h0 x hx

lemma cPair_smul (a b c : ℝ) (L0 L1 L2 : LieEnd N) :
    cPair (a • L0) (b • L1) (c • L2) = a * b * c * cPair L0 L1 L2 := by
  simp only [cPair, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma tc2_scale (hR : R ≠ 0) (F : ℝ → ℝ) :
    taylorCoeff 2 (fun t => (R ^ 8)⁻¹ * F (R ^ 2 * t)) = (R ^ 4)⁻¹ * taylorCoeff 2 F := by
  rw [YMFlow.Lib.Taylor.taylorCoeff_const_mul, YMFlow.Lib.Taylor.taylorCoeff_comp_mul]
  field_simp

/-- The summand of (e.vgraph) as a function of `t`. -/
def vterm (X : Lie N) (G : Fin 3 → MatLine N) (σ : Equiv.Perm (Fin 3)) (i j i' j' : Dir) (x : Dir → ℝ)
    (t : ℝ) : ℝ :=
  cPair (vgraphFactor X (G 0) 0 σ i j i' j' t x) (vgraphFactor X (G 1) 1 σ i j i' j' t x)
    (vgraphFactor X (G 2) 2 σ i j i' j' t x)

lemma Vgraph_scale (X : Lie N) (hR : 0 < R) {G G1 : Fin 3 → MatLine N} (hG : ∀ b, MScale R 2 (G b) (G1 b))
    {x : Dir → ℝ} (hx : x ≠ 0) : Vgraph X (R • x) G = (R ^ 4)⁻¹ * Vgraph X x G1 := by
  have key : ∀ σ i j i' j', taylorCoeff 2 (vterm X G σ i j i' j' (R • x)) =
      (R ^ 4)⁻¹ * taylorCoeff 2 (vterm X G1 σ i j i' j' x) := by
    intro σ i j i' j'
    have e : vterm X G σ i j i' j' (R • x) = fun t => (R ^ 8)⁻¹ * vterm X G1 σ i j i' j' x (R ^ 2 * t) := by
      funext t
      simp only [vterm, vgraphFactor_scale X hR (hG _) _ σ i j i' j' t hx, cPair_smul]
      rw [← mul_inv, ← mul_inv, ← pow_add, ← pow_add, vexp_sum]
    rw [e, tc2_scale hR.ne']
  show -(1 / 2) * ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ∑ i : Dir, ∑ j : Dir, ∑ i' : Dir, ∑ j' : Dir, taylorCoeff 2 (vterm X G σ i j i' j' (R • x)) =
    (R ^ 4)⁻¹ * (-(1 / 2) * ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ∑ i : Dir, ∑ j : Dir, ∑ i' : Dir, ∑ j' : Dir, taylorCoeff 2 (vterm X G1 σ i j i' j' x))
  simp only [key, ← Finset.mul_sum, mul_left_comm _ ((R ^ 4)⁻¹)]

lemma Ngraph_scale (hR : 0 < R) {N' N1 Nr Nr1 : VecLine N} {G G1 : MatLine N} (hN' : VScale R 3 N' N1)
    (hG : MScale R 2 G G1) (hN : VScale R 3 Nr Nr1) {x : Dir → ℝ} (hx : x ≠ 0) :
    Ngraph (R • x) N' G Nr = (R ^ 4)⁻¹ * Ngraph x N1 G1 Nr1 := by
  have key : ∀ i i', taylorCoeff 2 (fun t => cPair (N' t i (R • x)) (G t i i' (R • x)) (Nr t i' (R • x))) =
      (R ^ 4)⁻¹ * taylorCoeff 2 (fun t => cPair (N1 t i x) (G1 t i i' x) (Nr1 t i' x)) := by
    intro i i'
    have e : (fun t => cPair (N' t i (R • x)) (G t i i' (R • x)) (Nr t i' (R • x))) =
        fun t => (R ^ 8)⁻¹ * (fun s => cPair (N1 s i x) (G1 s i i' x) (Nr1 s i' x)) (R ^ 2 * t) := by
      funext t
      rw [hN' t i x hx, hG t i i' x hx, hN t i' x hx, cPair_smul, ← mul_inv, ← mul_inv, ← pow_add, ← pow_add]
    rw [e]
    exact tc2_scale hR.ne' (fun s => cPair (N1 s i x) (G1 s i i' x) (Nr1 s i' x))
  simp only [Ngraph, key, ← Finset.mul_sum, mul_left_comm _ ((R ^ 4)⁻¹)]

lemma mscale_vec {a b c a1 b1 c1 : MatLine N} (ha : MScale R 2 a a1) (hb : MScale R 2 b b1)
    (hc : MScale R 2 c c1) : ∀ k, MScale R 2 (![a, b, c] k) (![a1, b1, c1] k) := by
  intro k; fin_cases k
  exacts [ha, hb, hc]

/-- **The scaling of the integrand** (B:976-978): `𝔄_R(Rx) = R⁻⁴𝔄_1(x)`. -/
theorem Aint_scale (χ : ℝ → ℝ) (X : Lie N) (hR : 0 < R) (x : Dir → ℝ) :
    Aint χ X R (R • x) = (R ^ 4)⁻¹ * Aint χ X 1 x := by
  by_cases hx : x = 0
  · simp [Aint, hx]
  have hRx : R • x ≠ 0 := smul_ne_zero hR.ne' hx
  have hG : MScale R 2 (fun t => Gcirc X t R) (fun t => Gcirc X t 1) := fun t i j v _ => Gcirc_scale X t hR i j v
  have hGx : MScale R 2 (fun t => GchiLine χ X t R (R • x)) (fun t => GchiLine χ X t 1 x) :=
    fun t i j v _ => GchiLine_scale χ X t hR x i j v
  have hGc : MScale R 2 (fun t => GchiCirc χ X t R) (fun t => GchiCirc χ X t 1) :=
    fun t i j v _ => GchiCirc_scale χ X t hR i j v
  have hNs : VScale R 3 (fun t => NcircStar X t R) (fun t => NcircStar X t 1) :=
    fun t i v hv => NcircStar_scale X t hR i hv
  have hNr : VScale R 3 (fun t => Ncirc X t R) (fun t => Ncirc X t 1) := fun t i v hv => Ncirc_scale X t hR i hv
  have hNc : VScale R 3 (fun t => NchiCirc χ X t R) (fun t => NchiCirc χ X t 1) :=
    fun t i v _ => NchiCirc_scale χ X t hR i v
  have hNcs : VScale R 3 (fun t => NchiStar χ X t R) (fun t => NchiStar χ X t 1) :=
    fun t i v _ => NchiStar_scale χ X t hR i v
  simp only [Aint, if_neg hx, if_neg hRx]
  rw [Vgraph_scale X hR (mscale_vec hGx hG hG) hx, Vgraph_scale X hR (mscale_vec hG hGx hG) hx,
    Vgraph_scale X hR (mscale_vec hG hG hGx) hx, Vgraph_scale X hR (mscale_vec hG hG hG) hx,
    Ngraph_scale hR hNcs hG hNr hx, Ngraph_scale hR hNs hGc hNr hx, Ngraph_scale hR hNs hG hNc hx,
    Ngraph_scale hR hNs hG hNr hx, chiBr_smul χ hR.ne']
  ring

/-- **The continuum term does not depend on `R`**: `∫𝔄_R = ∫𝔄_1`. -/
theorem integral_Aint_eq (χ : ℝ → ℝ) (X : Lie N) (hR : 0 < R) :
    ∫ x, Aint χ X R x = ∫ x, Aint χ X 1 x := by
  have h := MeasureTheory.Measure.integral_comp_smul (μ := MeasureTheory.volume) (Aint χ X R) R
  have e1 : (fun x => Aint χ X R (R • x)) = fun x => (R ^ 4)⁻¹ * Aint χ X 1 x := funext (Aint_scale χ X hR)
  have hd : Module.finrank ℝ (Dir → ℝ) = 4 := Module.finrank_fin_fun ℝ
  rw [e1, MeasureTheory.integral_const_mul, hd] at h
  have h4 : (0 : ℝ) < R ^ 4 := by positivity
  rw [abs_of_pos (inv_pos.2 h4), smul_eq_mul] at h
  have h' := congrArg (fun y => R ^ 4 * y) h
  simp only [← mul_assoc, mul_inv_cancel₀ h4.ne', one_mul] at h'
  exact h'.symm

end YMFlow.M3.Proofs.Annulus
