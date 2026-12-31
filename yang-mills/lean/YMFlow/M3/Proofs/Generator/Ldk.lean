module

public import YMFlow.M3.Proofs.Generator.Cir
public import YMFlow.M3.Proofs.Generator.Cls
public import YMFlow.M3.Proofs.Generator.Mn

/-!
# l.generator, helper: the leads of the pairs

`cK X b κ κ' g`: the kernel `|s||s'| g_j(x) ad_X^j` in transport frames between two of the label spaces, for scalar
symbols `g` of the two directions. It is of the class `O_a`, it is a lead at either label, and l.compositions carries it
through the kernels which reproduce the affine fields.
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace YMFlow.M3.Proofs.Generator

open YMFlow YMFlow.M3 YMFlow.Lib.Taylor YMFlow.Lib.Resolvent

variable {N b c : ℕ} {X : Lie N} {κ κ' κ₀ : JSpace} {a : ℤ} {g : Fin 3 → Option Dir → Option Dir → ℝ → (Dir → ℝ) → ℝ}

/-- The scalar functions are symbols of the orders of `O_a`. -/
def Gd (a : ℤ) (c : ℕ) (g : Fin 3 → Option Dir → Option Dir → ℝ → (Dir → ℝ) → ℝ) : Prop :=
  ∀ (j : Fin 3) o o', Sym lr ((a : ℝ) - 4 + 2 * (j : ℕ)) c (fun R => g j o o' R.1)

/-- The kernel `|s||s'| g_j(x) ad_X^j`. -/
def cK (X : Lie N) (b : ℕ) (κ κ' : JSpace) (g : Fin 3 → Option Dir → Option Dir → ℝ → (Dir → ℝ) → ℝ) (R : ℝ) :
    TKer N κ.Ty κ'.Ty :=
  leadK X b κ κ' fun j s s' => (κ.len b s * κ'.len b s' * g j (κ.dir s) (κ'.dir s') R ((κ.sites b).pos s - (κ'.sites b).pos s')) • Zp X j

theorem Zp_comm (X : Lie N) (j : Fin 3) : Commute (adMat X) (Zp X j) := (Commute.refl _).pow_right _

theorem tlen_abs (hb : 1 ≤ b) (τ : TyJ) : |tlen b τ| ≤ 1 := by
  have h1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have h2 : |(b : ℝ)⁻¹| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; exact inv_le_one_of_one_le₀ h1
  unfold tlen
  split
  · simp
  · split_ifs
    · exact h2
    · simp

/-- The symbols with the lengths and the powers of `ad_X`. -/
theorem gd_sym (hb : 1 ≤ b) (hg : Gd a c g) (j : Fin 3) {T : Type} (f : T → TyJ × TyJ) (o : T → Option Dir × Option Dir)
    (p : T → LieIdx N × LieIdx N) : Sym (fun q : Rg × T => lr q.1) ((a : ℝ) - 4 + 2 * (j : ℕ)) c fun q x =>
      tlen b (f q.2).1 * tlen b (f q.2).2 * g j (o q.2).1 (o q.2).2 q.1.1 x * Zp X j (p q.2).1 (p q.2).2 := by
  have h1 := (Sym.fin lr_half fun t : Option Dir × Option Dir => hg j t.1 t.2).comp fun q : Rg × T => (q.1, o q.2)
  set A := ∑ α, ∑ β, |Zp X j α β| with hA
  have hZ : ∀ α β, |Zp X j α β| ≤ A := fun α β =>
    (Finset.single_le_sum (f := fun β => |Zp X j α β|) (fun _ _ => abs_nonneg _) (Finset.mem_univ β)).trans
      (Finset.single_le_sum (f := fun α => ∑ β, |Zp X j α β|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ α))
  have h2 := h1.smul (a := fun q : Rg × T => tlen b (f q.2).1 * tlen b (f q.2).2 * Zp X j (p q.2).1 (p q.2).2) (A := 1 * 1 * A) fun q => by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (tlen_abs hb _) (tlen_abs hb _) (abs_nonneg _) zero_le_one) (hZ _ _) (abs_nonneg _) (by norm_num)
  refine ⟨fun q => ?_, ?_⟩
  · have := h2.smooth q
    refine (congrArg (ContDiff ℝ ∞) (funext fun x => ?_)).mp this
    ring
  · obtain ⟨K, hK, hbd⟩ := h2.bound
    refine ⟨K, hK, fun q n x => (le_of_eq ?_).trans (hbd q n x)⟩
    refine congrArg (fun F => ‖iteratedFDeriv ℝ n F x‖) (funext fun y => ?_)
    ring

theorem fc_cK (R : ℝ) (j : Fin 3) (s : κ.Ty) (s' : κ'.Ty) : fc X (κ.sites b) (κ'.sites b) (cK X b κ κ' g R) j s s' =
    (κ.len b s * κ'.len b s' * g j (κ.dir s) (κ'.dir s') R ((κ.sites b).pos s - (κ'.sites b).pos s')) • Zp X j :=
  fc_oF X _ _ _ j s s'

theorem cK_comm (hb : 1 ≤ b) (R : ℝ) :
    (cK X b κ κ' g R).CommMagnetic X (κ.sites b) (κ'.sites b) ∧ (cK X b κ κ' g R).CommColourX X := by
  have hC : (cK X b κ κ' g R).CommColourX X := YMFlow.Lib.Torus.commColourX_ofFrame _ _ (fun s s' => fun α β => by
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact ContDiff.sum fun n _ => (contDiff_id.pow _).mul contDiff_const) fun t s s' =>
      Commute.sum_left _ _ _ fun j _ => (((Zp_comm X j).symm.smul_left _).smul_left _)
  refine ⟨commMagnetic_of_fc (shiftPos hb κ) (shiftPos hb κ') hC fun j u s s' => ?_, hC⟩
  rw [fc_cK, fc_cK, len_typ, len_typ, dir_typ, dir_typ, typ_shift, typ_shift, ← len_typ, ← len_typ, ← dir_typ, ← dir_typ,
    shiftPos hb κ, shiftPos hb κ', add_sub_add_right_eq_sub]

/-- **The class of the lead.** -/
theorem cK_rep (hb : 1 ≤ b) (hg : Gd a c g) : Rep X b κ κ' a (cK X b κ κ' g) := by
  refine ⟨fun R _ => cK_comm hb R, c, fun j R τ τ' α β x => tlen b τ * tlen b τ' * g j τ.2.2 τ'.2.2 R.1 x * Zp X j α β,
    fun j => ?_, fun j R s s' α β => ?_⟩
  · exact gd_sym hb hg j (T := TyJ × TyJ × LieIdx N × LieIdx N) (fun t => (t.1, t.2.1)) (fun t => (t.1.2.2, t.2.1.2.2)) fun t => t.2.2
  · rw [fc_cK, Matrix.smul_apply, smul_eq_mul, len_typ, len_typ, dir_typ, dir_typ]

/-- The lead functions at the first label. -/
def flL (X : Lie N) (b : ℕ) (g : Fin 3 → Option Dir → Option Dir → ℝ → (Dir → ℝ) → ℝ) : LFam N :=
  fun o R j τ α β x => 1 * tlen b τ * g j o τ.2.2 R x * Zp X j α β

/-- The lead functions at the second label. -/
def flR (X : Lie N) (b : ℕ) (g : Fin 3 → Option Dir → Option Dir → ℝ → (Dir → ℝ) → ℝ) : LFam N :=
  fun o R j τ α β x => 1 * tlen b τ * g j τ.2.2 o R x * Zp X j α β

theorem flL_lead (hb : 1 ≤ b) (hg : Gd a c g) : Compositions.IsLeadFun X a (flL X b g) := by
  refine lead_of_sym (c := c) (fun j => ?_) fun o R j τ y _ => ?_
  · exact gd_sym hb hg j (T := Option Dir × TyJ × LieIdx N × LieIdx N) (fun t => ((false, 0, none), t.2.1))
      (fun t => (t.1, t.2.1.2.2)) fun t => t.2.2
  · exact (Zp_comm X j).smul_right (1 * tlen b τ * g j o τ.2.2 R y)

theorem flR_lead (hb : 1 ≤ b) (hg : Gd a c g) : Compositions.IsLeadFun X a (flR X b g) := by
  refine lead_of_sym (c := c) (fun j => ?_) fun o R j τ y _ => ?_
  · exact gd_sym hb hg j (T := Option Dir × TyJ × LieIdx N × LieIdx N) (fun t => ((false, 0, none), t.2.1))
      (fun t => (t.2.1.2.2, t.1)) fun t => t.2.2
  · exact (Zp_comm X j).smul_right (1 * tlen b τ * g j τ.2.2 o R y)

theorem cK_L (R : ℝ) : Compositions.leadL b X κ κ' (flL X b g) R = cK X b κ κ' g R := by
  rw [leadL_eq]
  refine congrArg (leadK X b κ κ') ?_
  funext j s s' α β
  show κ.len b s * (1 * tlen b (κ'.typ b s') * g j (κ.dir s) (κ'.typ b s').2.2 R _ * Zp X j α β) = _ * Zp X j α β
  rw [← len_typ, ← dir_typ]; ring

theorem cK_R (R : ℝ) : Compositions.leadR b X κ κ' (flR X b g) R = cK X b κ κ' g R := by
  rw [leadR_eq']
  refine congrArg (leadK X b κ κ') ?_
  funext j s s' α β
  show κ'.len b s' * (1 * tlen b (κ.typ b s) * g j (κ.typ b s).2.2 (κ'.dir s') R _ * Zp X j α β) = _ * Zp X j α β
  rw [← len_typ, ← dir_typ]; ring

/-- `F` has the lead `g` up to `O_{a-2}`. -/
def Ld (X : Lie N) (b : ℕ) (κ κ' : JSpace) (a : ℤ) (g : Fin 3 → Option Dir → Option Dir → ℝ → (Dir → ℝ) → ℝ)
    (F : ℝ → TKer N κ.Ty κ'.Ty) : Prop := Rep X b κ κ' (a - 2) fun R => F R - cK X b κ κ' g R

theorem Ld.rep (hb : 1 ≤ b) (hg : Gd a c g) {F : ℝ → TKer N κ.Ty κ'.Ty} (h : Ld X b κ κ' a g F) : Rep X b κ κ' a F :=
  ((Rep.mono h (by omega)).add (cK_rep hb hg)).congr fun R _ => (sub_add_cancel _ _).symm

variable (hC : Compositions.Stmt N)
include hC

theorem Ld.mul_l (hX : ‖X‖ = 1) (hb : 1 ≤ b) (hg : Gd a c g) {J : TKer N κ.Ty κ₀.Ty} (hJ : Jk X b κ κ₀ J)
    (hA : ∀ c d, J.MapsAtZero (Compositions.jAffine b κ₀ c d) (Compositions.jAffine b κ c d)) {F : ℝ → TKer N κ₀.Ty κ'.Ty}
    (h : Ld X b κ₀ κ' a g F) : Ld X b κ κ' a g fun R => J.mul (F R) := by
  have h1 := ((hC b hb X hX κ κ₀ κ' a J hJ.exp hJ.mag hJ.col).2.2.1 F (flL X b g) (flL_lead hb hg) (h.rep hb hg).toClass
    (by have := Rep.toClass h; simp only [cK_L]; exact this)).2.2.2 hA
  simp only [cK_L] at h1
  exact Rep.ofClass hb h1

theorem Ld.mul_r (hX : ‖X‖ = 1) (hb : 1 ≤ b) (hg : Gd a c g) {J : TKer N κ.Ty κ₀.Ty} (hJ : Jk X b κ κ₀ J)
    (hA : ∀ c d, J.MapsAtZero (Compositions.jAffine b κ₀ c d) (Compositions.jAffine b κ c d)) {F : ℝ → TKer N κ'.Ty κ₀.Ty}
    (h : Ld X b κ' κ₀ a g F) : Ld X b κ' κ a g fun R => (F R).mul J.adj := by
  have h1 := ((hC b hb X hX κ κ₀ κ' a J hJ.exp hJ.mag hJ.col).2.2.2 F (flR X b g) (flR_lead hb hg) (h.rep hb hg).toClass
    (by have := Rep.toClass h; simp only [cK_R]; exact this)).2.2.2 hA
  simp only [cK_R] at h1
  exact Rep.ofClass hb h1

end YMFlow.M3.Proofs.Generator
