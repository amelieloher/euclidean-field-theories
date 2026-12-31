module

public import YMFlow.M3.Proofs.Generator.Ldk
public import YMFlow.M3.Statements.Frames

/-!
# l.generator, helper: the leads of x.scaling

The kernels `𝔰G̊_R𝔰*` and `N̊_R` (with their extension by zero) of l.generator and x.scaling are the kernels `cK` of the
symbols `gG`, `gN`: the cutoff at the origin is one at the displacements of the labels. Hence the leads of the families
`𝒢_f`, `𝒩_f`, `𝒢_c`, `𝒩_c` of valid joint data.
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace YMFlow.M3.Proofs.Generator

open YMFlow YMFlow.M3 YMFlow.Lib.Taylor YMFlow.Lib.Resolvent

variable {N b c : ℕ} {X : Lie N} {κ κ' κ₀ : JSpace} {a : ℤ}

/-- The symbols of `G̊_R`. -/
def gG (b : ℕ) (j : Fin 3) (o o' : Option Dir) (R : ℝ) (x : Dir → ℝ) : ℝ :=
  match o, o' with
  | some i, some i' => cG b j i i' R x
  | _, _ => 0

/-- The symbols of `N̊_R`. -/
def gN (b : ℕ) (j : Fin 3) (_ o' : Option Dir) (R : ℝ) (x : Dir → ℝ) : ℝ :=
  match o' with
  | some i' => cN b j i' R x
  | none => 0

theorem gd_gG (hb : 1 ≤ b) : Gd 2 1 (gG b) := fun j o o' => by
  match o, o' with
  | some i, some i' => exact sym_cG hb j i i'
  | none, _ => exact Sym.zero
  | some _, none => exact Sym.zero

theorem gd_gN (hb : 1 ≤ b) : Gd 1 1 (gN b) := fun j _ o' => by
  match o' with
  | some i' => exact sym_cN hb j i'
  | none => exact Sym.zero

theorem Gd.smul {g : Fin 3 → Option Dir → Option Dir → ℝ → (Dir → ℝ) → ℝ} (h : Gd a c g) (r : ℝ) :
    Gd a c fun j o o' R x => r * g j o o' R x := fun j o o' => sym_cmul r (h j o o')

theorem midpt_int (e : Link ℤ) : ∃ z : Dir → ℤ, ∀ i, midpt e i = z i / 2 := by
  refine ⟨fun i => 2 * e.1 i + if i = e.2 then 1 else 0, fun i => ?_⟩
  show (e.1 i : ℝ) + (1 / 2 : ℝ) * (Pi.single e.2 (1 : ℝ) : Dir → ℝ) i = _
  rw [Pi.single_apply]
  push_cast
  split_ifs <;> ring

/-- The positions of the labels are in `(2b)⁻¹ℤ⁴`. -/
theorem pos_int (hb : 1 ≤ b) (κ : JSpace) (s : κ.Ty) : ∃ z : Dir → ℤ, ∀ i, (κ.sites b).pos s i = z i / (2 * (b : ℝ)) := by
  have h1 : (b : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ b := by exact_mod_cast hb
                              positivity
  have hf : ∀ e : Link ℤ, ∃ z : Dir → ℤ, ∀ i, (fineLinkSites b).pos e i = z i / (2 * (b : ℝ)) := fun e => by
    obtain ⟨z, hz⟩ := midpt_int e
    exact ⟨z, fun i => by show (b : ℝ)⁻¹ * midpt e i = _; rw [hz]; field_simp⟩
  have hc : ∀ e : Link ℤ, ∃ z : Dir → ℤ, ∀ i, linkSites.pos e i = z i / (2 * (b : ℝ)) := fun e => by
    obtain ⟨z, hz⟩ := midpt_int e
    exact ⟨fun i => b * z i, fun i => by show midpt e i = _; rw [hz]; push_cast; field_simp⟩
  cases κ with
  | joint => cases s with
    | inl e => exact hf e
    | inr e => exact hc e
  | fineL => exact hf s
  | coarseL => exact hc s
  | fineP => exact ⟨fun i => 2 * s i, fun i => by show (b : ℝ)⁻¹ * (s i : ℝ) = _; push_cast; field_simp⟩
  | coarseP => exact ⟨fun i => 2 * b * s i, fun i => by show (s i : ℝ) = _; push_cast; field_simp⟩

/-- The displacements of two labels: zero, or beyond the cutoff. -/
theorem disp (hb : 1 ≤ b) (s : κ.Ty) (s' : κ'.Ty) (h : (κ.sites b).pos s - (κ'.sites b).pos s' ≠ 0) :
    (3 * (b : ℝ))⁻¹ < ‖(κ.sites b).pos s - (κ'.sites b).pos s'‖ := by
  have h1 : (0 : ℝ) < b := by exact_mod_cast hb
  obtain ⟨z, hz⟩ := pos_int hb κ s
  obtain ⟨z', hz'⟩ := pos_int hb κ' s'
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  rw [Pi.sub_apply, hz, hz', Pi.zero_apply, ← sub_div] at hi
  have h2 : z i - z' i ≠ 0 := fun h0 => hi (by rw [← Int.cast_sub, h0]; simp)
  have h3 : (1 : ℝ) ≤ |((z i - z' i : ℤ) : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h2
  have h4 := norm_le_pi_norm ((κ.sites b).pos s - (κ'.sites b).pos s') i
  rw [Pi.sub_apply, hz, hz', ← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos (show (0 : ℝ) < 2 * b by positivity), ← Int.cast_sub] at h4
  refine lt_of_lt_of_le ?_ ((div_le_div_of_nonneg_right h3 (by positivity)).trans h4)
  rw [one_div]
  exact inv_strictAnti₀ (by positivity) (by linarith)

/-- **`𝔰G̊_R𝔰*` is the lead `gG`.** -/
theorem ofFrame_G (hb : 1 ≤ b) (R : ℝ) (i : κ.Ty → Dir) (i' : κ'.Ty → Dir) (hi : ∀ s, κ.dir s = some (i s))
    (hi' : ∀ s, κ'.dir s = some (i' s)) (r : κ.Ty → κ'.Ty → ℝ) (hr : ∀ s s', r s s' = κ.len b s * κ'.len b s') :
    TKer.ofFrame X (κ.sites b) (κ'.sites b) (fun t s s' => r s s' •
      extZero (Gcirc X t R (i s) (i' s')) ((κ.sites b).pos s - (κ'.sites b).pos s')) = cK X b κ κ' (gG b) R := by
  refine congrArg (TKer.ofFrame X (κ.sites b) (κ'.sites b)) ?_
  funext t s s'
  beta_reduce
  rw [hr, hi, hi']
  simp only [gG]
  by_cases h : (κ.sites b).pos s - (κ'.sites b).pos s' = 0
  · rw [h, extZero, if_pos rfl, smul_zero]
    exact (Finset.sum_eq_zero fun j _ => by rw [cG_zero hb, mul_zero, zero_smul, smul_zero]).symm
  · rw [extZero, if_neg h, Gcirc_th X t R _ _ (thc_one hb (disp hb s s' h).le), Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [smul_smul]; congr 1; ring

/-- **`N̊_R` is the lead `gN`.** -/
theorem ofFrame_N (hb : 1 ≤ b) {R : ℝ} (hR : 2 ≤ R) (i' : κ'.Ty → Dir) (hi' : ∀ s, κ'.dir s = some (i' s)) (r ρ : ℝ)
    (hr : ∀ (s : κ.Ty) s', r = κ.len b s * κ'.len b s' * ρ) :
    TKer.ofFrame X (κ.sites b) (κ'.sites b) (fun t s s' => r •
      extZero (Ncirc X t R (i' s')) ((κ.sites b).pos s - (κ'.sites b).pos s')) =
      cK X b κ κ' (fun j o o' R x => ρ * gN b j o o' R x) R := by
  funext n s s'
  set x := (κ.sites b).pos s - (κ'.sites b).pos s' with hx
  set P : ℝ → LieEnd N := fun t => ∑ j : Fin 3, t ^ (j : ℕ) • ((κ.len b s * κ'.len b s' * (ρ * cN b j (i' s') R x)) • Zp X j) with hP
  have e2 : cK X b κ κ' (fun j o o' R x => ρ * gN b j o o' R x) R n s s' =
      tcM_Scaling n fun t => Upsilon X t ((κ.sites b).pos s) ((κ'.sites b).pos s') * P t := by
    show tcM_Scaling n (fun t => Upsilon X t _ _ * _) = _
    simp only [hi', gN]; rfl
  have hPs : SmM P := fun α β => by
    simp only [hP, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact ContDiff.sum fun n _ => (contDiff_id.pow _).mul contDiff_const
  rw [e2]
  show tcM_Scaling n (fun t => Upsilon X t _ _ * (r • extZero (Ncirc X t R (i' s')) x)) = _
  by_cases h : x = 0
  · refine congrArg _ (funext fun t => congrArg _ ?_)
    rw [h, extZero, if_pos rfl, smul_zero]
    exact (Finset.sum_eq_zero fun j _ => by rw [h, cN_zero hb, mul_zero, mul_zero, zero_smul, smul_zero]).symm
  · set M : LieEnd N := (r * (-(1 / 2) * (perpV x (i' s') * cS2 b R x))) • (Zp X 1 * Zp X 2) with hM
    have hd : (3 * (b : ℝ))⁻¹ < ‖x‖ := disp hb s s' h
    have h1 : ∀ t, r • extZero (Ncirc X t R (i' s')) x = P t + t ^ 3 • M := fun t => by
      rw [extZero, if_neg h, Ncirc_th hb X t hR _ hd, smul_add, Finset.smul_sum]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_) ?_
      · rw [hr s s', smul_smul, smul_smul, smul_smul]; congr 1; ring
      · rw [hM, smul_smul, smul_smul, smul_smul]; congr 1; ring
    have h2 : SmM fun t : ℝ => t ^ 3 • M := fun α β => by
      simp only [Matrix.smul_apply, smul_eq_mul]; exact (contDiff_id.pow _).mul contDiff_const
    simp only [h1]
    refine tcM_mul_congr_right (smM_Upsilon X _ _) (hPs.add h2) hPs (by omega) fun k hk => ?_
    rw [tcM_add_Scaling hPs h2 (by omega), add_eq_left]
    funext α β
    show taylorCoeff k (fun t : ℝ => t ^ 3 * M α β) = 0
    rw [show (fun t : ℝ => t ^ 3 * M α β) = fun t => M α β * t ^ 3 from funext fun t => mul_comm _ _, taylorCoeff_const_mul,
      taylorCoeff_pow, if_neg (by omega), mul_zero]

theorem sGs_eq (hb : 1 ≤ b) (R : ℝ) : sGsKer b X R = cK X b .joint .joint (gG b) R :=
  ofFrame_G (κ := .joint) (κ' := .joint) hb R jdir jdir (fun _ => rfl) (fun _ => rfl) (fun e e' => jlen b e * jlen b e') fun _ _ => rfl

/-! ## The families of valid joint data -/

theorem fluxScale_id {S S' : Type} (F : TKer N S S') : F.fluxScale 1 = F := by
  funext n; simp [TKer.fluxScale]

theorem fineX_id (X : Lie N) : fineX 1 X = X := by simp [fineX]

theorem fineL_id : fineLinkSites 1 = linkSites := by
  have h1 : (fun e => ((1 : ℕ) : ℝ)⁻¹ • midpt e) = midpt := by funext e; simp
  have h2 : (fun (u : Pt ℤ) (e : Link ℤ) => (e.1 + coarseZ 1 u, e.2)) = fun u e => (e.1 + u, e.2) := by
    funext u e; rw [Lib.Misc.coarseZ_one]
  unfold fineLinkSites
  rw [h1, h2]; rfl

theorem fineP_id : finePtSites 1 = ptSites := by
  have h1 : (fun x => ((1 : ℕ) : ℝ)⁻¹ • ptR x) = ptR := by funext e; simp
  have h2 : (fun (u x : Pt ℤ) => x + coarseZ 1 u) = fun u x => x + u := by
    funext u e; rw [Lib.Misc.coarseZ_one]
  unfold finePtSites
  rw [h1, h2]; rfl

theorem off_one (x : Pt ℤ) : cellOffZ 1 x = 0 := by funext i; simp [cellOffZ]

theorem rep_one_L {F : ℝ → TKer N (Link ℤ) (Link ℤ)} (h : Rep X 1 .fineL .fineL a F) : Rep X b .coarseL .coarseL a F := by
  obtain ⟨c, φ, h1, h2⟩ := h.rep
  have hs : JSpace.fineL.sites 1 = JSpace.coarseL.sites b := fineL_id
  refine ⟨fun R hR => ?_, c, fun j R τ τ' => φ j R (true, 0, τ.2.2) (true, 0, τ'.2.2), fun j => ?_, fun j R s s' α β => ?_⟩
  · have := h.comm R hR; rwa [hs] at this
  · exact (h1 j).comp fun p : Rg × TyJ × TyJ × LieIdx N × LieIdx N => (p.1, (true, 0, p.2.1.2.2), (true, 0, p.2.2.1.2.2), p.2.2.2)
  · have := h2 j R s s' α β
    rw [hs, show JSpace.fineL.typ 1 s = (true, 0, some s.2) by rw [← off_one s.1]; rfl,
      show JSpace.fineL.typ 1 s' = (true, 0, some s'.2) by rw [← off_one s'.1]; rfl] at this
    exact this

theorem rep_one_P {F : ℝ → TKer N (Pt ℤ) (Link ℤ)} (h : Rep X 1 .fineP .fineL a F) : Rep X b .coarseP .coarseL a F := by
  obtain ⟨c, φ, h1, h2⟩ := h.rep
  have hs : JSpace.fineL.sites 1 = JSpace.coarseL.sites b := fineL_id
  have hs' : JSpace.fineP.sites 1 = JSpace.coarseP.sites b := fineP_id
  refine ⟨fun R hR => ?_, c, fun j R τ τ' => φ j R (true, 0, τ.2.2) (true, 0, τ'.2.2), fun j => ?_, fun j R s s' α β => ?_⟩
  · have := h.comm R hR; rwa [hs, hs'] at this
  · exact (h1 j).comp fun p : Rg × TyJ × TyJ × LieIdx N × LieIdx N => (p.1, (true, 0, p.2.1.2.2), (true, 0, p.2.2.1.2.2), p.2.2.2)
  · have := h2 j R s s' α β
    rw [hs, hs', show JSpace.fineP.typ 1 s = (true, 0, none) by rw [← off_one s]; rfl,
      show JSpace.fineL.typ 1 s' = (true, 0, some s'.2) by rw [← off_one s'.1]; rfl] at this
    exact this

variable {ε : ℝ} {K : Construction N ε} {q : ℕ} {Fd : M2.PertFlow K q} {J : JointData N}

section Fam

variable (hS : Scaling.Stmt N ε K) (hq : 1 ≤ q) (hX : ‖X‖ ≤ 1) (hJ : J.Valid K (Fd.Winf 0) X)
include hS hq hX hJ

theorem ld_Gf (hb : 1 ≤ K.b) : Ld X K.b .fineL .fineL 2 (gG K.b) fun R => J.Gf K.b (K.b * R) := by
  have h1 := Rep.ofClass (κ := .fineL) (κ' := .fineL) hb ((hS q hq Fd X hX K.b hb).1 J.Gc J.Sc hJ.1).2.1
  refine h1.congr fun R _ => congrArg₂ (· - ·) rfl ?_
  refine (ofFrame_G (κ := .fineL) (κ' := .fineL) hb R Prod.snd Prod.snd (fun _ => rfl) (fun _ => rfl)
    (fun _ _ => ((K.b : ℝ) ^ 2)⁻¹) fun _ _ => ?_).symm
  show _ = (K.b : ℝ)⁻¹ * (K.b : ℝ)⁻¹
  rw [← mul_inv, pow_two]

theorem ld_Nf (hb : 1 ≤ K.b) : Ld X K.b .fineP .fineL 1 (fun j o o' R x => ((K.b : ℝ) ^ 2)⁻¹ * gN K.b j o o' R x)
    fun R => (J.Sf K.b (K.b * R)).mul (Dker0 (fineX K.b X)).adj := by
  have h1 := Rep.ofClass (κ := .fineP) (κ' := .fineL) hb ((hS q hq Fd X hX K.b hb).1 J.Gc J.Sc hJ.1).2.2
  refine h1.congr fun R hR => congrArg₂ (· - ·) rfl ?_
  refine (ofFrame_N (κ := .fineP) (κ' := .fineL) hb hR Prod.snd (fun _ => rfl) ((K.b : ℝ) ^ 3)⁻¹ _ fun _ _ => ?_).symm
  show _ = 1 * (K.b : ℝ)⁻¹ * _
  rw [one_mul, ← mul_inv, pow_succ, mul_comm]

theorem ld_Gc (hb : 1 ≤ K.b) : Ld X K.b .coarseL .coarseL 2 (gG K.b) J.Gc := by
  have h1 := rep_one_L (b := K.b) (Rep.ofClass (κ := .fineL) (κ' := .fineL) le_rfl ((hS q hq Fd X hX 1 le_rfl).1 J.Gc J.Sc hJ.1).2.1)
  refine h1.congr fun R _ => ?_
  rw [Nat.cast_one, one_mul, fluxScale_id, fineL_id]
  refine congrArg₂ (· - ·) rfl ?_
  refine (ofFrame_G (κ := .coarseL) (κ' := .coarseL) hb R Prod.snd Prod.snd (fun _ => rfl) (fun _ => rfl)
    (fun _ _ => ((1 : ℝ) ^ 2)⁻¹) fun _ _ => ?_).symm
  show _ = (1 : ℝ) * 1
  norm_num

theorem ld_Nc (hb : 1 ≤ K.b) : Ld X K.b .coarseP .coarseL 1 (gN K.b) fun R => (J.Sc R).mul (Dker0 X).adj := by
  have h1 := rep_one_P (b := K.b) (Rep.ofClass (κ := .fineP) (κ' := .fineL) le_rfl ((hS q hq Fd X hX 1 le_rfl).1 J.Gc J.Sc hJ.1).2.2)
  refine h1.congr fun R hR => ?_
  rw [Nat.cast_one, one_mul, fluxScale_id, fineL_id, fineP_id, fineX_id]
  refine congrArg₂ (· - ·) rfl ?_
  have h2 := ofFrame_N (X := X) (κ := .coarseP) (κ' := .coarseL) hb hR Prod.snd (fun _ => rfl) ((1 : ℝ) ^ 3)⁻¹ 1 fun _ _ => by
    show _ = (1 : ℝ) * 1 * 1
    norm_num
  simp only [one_mul] at h2
  exact h2.symm

end Fam

end YMFlow.M3.Proofs.Generator
