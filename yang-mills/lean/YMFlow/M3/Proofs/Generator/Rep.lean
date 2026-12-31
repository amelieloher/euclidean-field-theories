module

public import YMFlow.M3.Proofs.Generator.Lev14
public import YMFlow.M3.Statements.Joint
public import YMFlow.Lib.Torus.Torus09
public import YMFlow.Lib.Resolvent.PK2

/-!
# l.generator, helper: families of kernels given by symbols in transport frames

`Rep X b κ κ' a F`: the kernels `F R` commute with the magnetic translations and with `ad_X`, and their coefficients
in transport frames are, at all displacements, the values of symbols of the order `a - 4 + 2j`, uniformly in `R`.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ContDiff

namespace YMFlow.M3.Proofs.Generator

open YMFlow YMFlow.Lib.Ward YMFlow.M3 YMFlow.Lib.Taylor

variable {N : ℕ} {S S' : Type}

/-- The radii. -/
abbrev Rg : Type := {R : ℝ // 2 ≤ R}

/-- The logarithm of the radius. -/
def lr (R : Rg) : ℝ := Real.log R.1

theorem lr_half (R : Rg) : 1 / 2 ≤ lr R := by
  have h1 : Real.log 2 ≤ Real.log R.1 := Real.log_le_log (by norm_num) R.2
  have h2 := Real.log_two_gt_d9
  unfold lr; linarith

/-- The types of the labels. -/
abbrev TyJ : Type := Bool × Pt ℤ × Option Dir

/-- The kernel whose coefficients in transport frames are those of `Λ`. -/
def oF (X : Lie N) (dS : SiteData S) (dS' : SiteData S') (Λ : TKer N S S') : TKer N S S' :=
  TKer.ofFrame X dS dS' fun t s s' => Λ.eval t s s'

theorem fc_oF (X : Lie N) (dS : SiteData S) (dS' : SiteData S') (Λ : TKer N S S') (j : Fin 3) (s : S) (s' : S') :
    fc X dS dS' (oF X dS dS' Λ) j s s' = Λ j s s' :=
  (tcM_frame_ofFrame X dS dS' _ s s' (smM_eval Λ s s') j).trans (tcM_eval_Scaling Λ s s' j)

theorem fc_zero (X : Lie N) (dS : SiteData S) (dS' : SiteData S') (j : Fin 3) (s : S) (s' : S') :
    fc X dS dS' (0 : TKer N S S') j s s' = 0 := by
  funext α β
  have h := YMFlow.Lib.Resolvent.taylorCoeff_frame_sub X dS dS' (0 : TKer N S S') 0 j s s' α β
  rw [sub_self, sub_self] at h
  exact h

theorem eval_rsmul (r : ℝ) (F : TKer N S S') (t : ℝ) (s : S) (s' : S') :
    (r • F).eval t s s' = (r • (1 : LieEnd N)) * F.eval t s s' := by
  rw [smul_mul_assoc, one_mul]
  simp only [TKer.eval, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun n _ => smul_comm _ _ _

theorem fc_rsmul (X : Lie N) (dS : SiteData S) (dS' : SiteData S') (r : ℝ) (F : TKer N S S') (j : Fin 3) (s : S) (s' : S') :
    fc X dS dS' (r • F) j s s' = r • fc X dS dS' F j s s' := by
  have h1 : (fun t => (r • F).frame X dS dS' t s s') = fun t => (r • (1 : LieEnd N)) * F.frame X dS dS' t s s' := by
    funext t
    rw [TKer.frame, eval_rsmul, TKer.frame, smul_mul_assoc, smul_mul_assoc, one_mul, one_mul, mul_smul_comm]
  unfold fc
  rw [h1, tcM_const_mul _ (smM_frame X dS dS' F s s') (by omega), smul_mul_assoc, one_mul]

theorem comm_rsmul {X : Lie N} {dS : SiteData S} {dS' : SiteData S'} (r : ℝ) {F : TKer N S S'}
    (h : F.CommMagnetic X dS dS' ∧ F.CommColourX X) : (r • F).CommMagnetic X dS dS' ∧ (r • F).CommColourX X := by
  refine ⟨fun u hu n s s' α β => ?_, fun n s s' => ?_⟩
  · have h1 := congrFun (congrFun (tcM_const_mul (r • (1 : LieEnd N)) (((YMFlow.Lib.Torus.smM_magPhase X ((u 0 : ℝ) * dS.pos s 1)).mul
      (smM_eval F (dS.shift u s) (dS'.shift u s'))).mul (YMFlow.Lib.Torus.smM_magPhase X (-((u 0 : ℝ) * dS'.pos s' 1))))
      (show (n : ℕ) ≤ 2 by omega)) α) β
    have h2 : tcM_Scaling n (fun t => magPhase X t ((u 0 : ℝ) * dS.pos s 1) * F.eval t (dS.shift u s) (dS'.shift u s') *
        magPhase X t (-((u 0 : ℝ) * dS'.pos s' 1))) = F n s s' := by
      funext γ δ; exact h.1 u hu n s s' γ δ
    rw [h2, smul_mul_assoc, one_mul] at h1
    refine Eq.trans ?_ h1
    refine congrArg (taylorCoeff n) (funext fun t => congrFun (congrFun ?_ α) β)
    rw [eval_rsmul, smul_mul_assoc, smul_mul_assoc, one_mul, one_mul, mul_smul_comm, smul_mul_assoc]
  · show adMat X * (r • F n s s') = (r • F n s s') * adMat X
    rw [mul_smul_comm, smul_mul_assoc, h.2 n s s']

theorem comm_zero (X : Lie N) (dS : SiteData S) (dS' : SiteData S') :
    (0 : TKer N S S').CommMagnetic X dS dS' ∧ (0 : TKer N S S').CommColourX X := by
  refine ⟨fun u _ n s s' α β => ?_, fun n s s' => ?_⟩
  · have e : ∀ t, (0 : TKer N S S').eval t (dS.shift u s) (dS'.shift u s') = 0 := fun t => by
      simp [TKer.eval]
    simp only [e, mul_zero, zero_mul]
    show taylorCoeff n (fun _ => (0 : ℝ)) = 0
    simp [taylorCoeff]
  · show adMat X * 0 = 0 * adMat X
    rw [mul_zero, zero_mul]

theorem symF_mono {T T' : Type} {e e' : ℝ} {c c' : ℕ} {f : Rg → Fam N T T'} (h : SymF lr e c f) (he : e ≤ e')
    (hc : c ≤ c') : SymF lr e' c' f :=
  h.mono (fun p : Rg × T × T' × LieIdx N × LieIdx N => lr_half p.1) he hc

/-- A family of kernels given by symbols. -/
structure Rep (X : Lie N) (b : ℕ) (κ κ' : JSpace) (a : ℤ) (F : ℝ → TKer N κ.Ty κ'.Ty) : Prop where
  comm : ∀ R : ℝ, 2 ≤ R → (F R).CommMagnetic X (κ.sites b) (κ'.sites b) ∧ (F R).CommColourX X
  rep : ∃ (c : ℕ) (φ : Fin 3 → Rg → Fam N TyJ TyJ), (∀ j : Fin 3, SymF lr ((a : ℝ) - 4 + 2 * (j : ℕ)) c (φ j)) ∧
    ∀ (j : Fin 3) (R : Rg) s s' α β, fc X (κ.sites b) (κ'.sites b) (F R.1) j s s' α β =
      φ j R (κ.typ b s) (κ'.typ b s') α β ((κ.sites b).pos s - (κ'.sites b).pos s')

namespace Rep

variable {X : Lie N} {b : ℕ} {κ κ' : JSpace} {a a' : ℤ} {F G : ℝ → TKer N κ.Ty κ'.Ty}

theorem sub (h : Rep X b κ κ' a F) (h' : Rep X b κ κ' a G) : Rep X b κ κ' a fun R => F R - G R := by
  obtain ⟨c, φ, h1, h2⟩ := h.rep
  obtain ⟨c', φ', h1', h2'⟩ := h'.rep
  refine ⟨fun R hR => ⟨YMFlow.Lib.Torus.commMagnetic_sub (h.comm R hR).1 (h'.comm R hR).1,
    YMFlow.Lib.Misc.commColourX_sub (h.comm R hR).2 (h'.comm R hR).2⟩, max c c',
    fun j R τ τ' α β x => φ j R τ τ' α β x - φ' j R τ τ' α β x, fun j => ?_, fun j R s s' α β => ?_⟩
  · exact (symF_mono (h1 j) le_rfl (le_max_left _ _)).sub (symF_mono (h1' j) le_rfl (le_max_right _ _))
  · exact (YMFlow.Lib.Resolvent.taylorCoeff_frame_sub X _ _ _ _ j s s' α β).trans
      (congrArg₂ (· - ·) (h2 j R s s' α β) (h2' j R s s' α β))

/-- The families with the coefficient functions `0`. -/
theorem of_zero (hc : ∀ R : ℝ, 2 ≤ R → (F R).CommMagnetic X (κ.sites b) (κ'.sites b) ∧ (F R).CommColourX X)
    (h0 : ∀ (j : Fin 3) (R : Rg) s s', fc X (κ.sites b) (κ'.sites b) (F R.1) j s s' = 0) : Rep X b κ κ' a F :=
  ⟨hc, 0, fun _ _ _ _ _ _ _ => 0, fun _ => Sym.zero, fun j R s s' α β => by rw [h0]; rfl⟩

theorem mono (h : Rep X b κ κ' a F) (ha : a ≤ a') : Rep X b κ κ' a' F := by
  obtain ⟨c, φ, h1, h2⟩ := h.rep
  refine ⟨h.comm, c, φ, fun j => symF_mono (h1 j) ?_ le_rfl, h2⟩
  have : (a : ℝ) ≤ a' := by exact_mod_cast ha
  linarith

theorem congr (h : Rep X b κ κ' a F) (hG : ∀ R : ℝ, 2 ≤ R → G R = F R) : Rep X b κ κ' a G := by
  obtain ⟨c, φ, h1, h2⟩ := h.rep
  exact ⟨fun R hR => by rw [hG R hR]; exact h.comm R hR, c, φ, h1, fun j R => by rw [hG R.1 R.2]; exact h2 j R⟩

theorem smul (r : ℝ) (h : Rep X b κ κ' a F) : Rep X b κ κ' a fun R => r • F R := by
  obtain ⟨c, φ, h1, h2⟩ := h.rep
  refine ⟨fun R hR => comm_rsmul r (h.comm R hR), c, fun j R τ τ' α β x => r * φ j R τ τ' α β x,
    fun j => (h1 j).smul (a := fun _ => r) (A := |r|) fun _ => le_rfl, fun j R s s' α β => ?_⟩
  rw [fc_rsmul]; exact congrArg (r * ·) (h2 j R s s' α β)

theorem zero : Rep X b κ κ' a fun _ => (0 : TKer N κ.Ty κ'.Ty) :=
  of_zero (fun _ _ => comm_zero X _ _) fun j _ s s' => fc_zero X _ _ j s s'

theorem add (h : Rep X b κ κ' a F) (h' : Rep X b κ κ' a G) : Rep X b κ κ' a fun R => F R + G R :=
  (h.sub (h'.smul (-1))).congr fun R _ => by rw [neg_one_smul, sub_neg_eq_add]

theorem neg (h : Rep X b κ κ' a F) : Rep X b κ κ' a fun R => -F R :=
  (h.smul (-1)).congr fun R _ => by rw [neg_one_smul]

/-- The weight `1 + ‖x‖` against the Euclidean norm. -/
theorem wt_rpow {x : Dir → ℝ} (hx : 1 ≤ enorm4 x) (s : ℝ) : (1 + ‖x‖) ^ s ≤ 2 ^ |s| * enorm4 x ^ s := by
  have h1 := Lib.Poly.enorm4_le x
  have h2 : ‖x‖ ≤ enorm4 x := by simpa using YMFlow.Lib.Laplace.norm_pow_le_enorm4 x 1
  have h0 := norm_nonneg x
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs, ← Real.mul_rpow (by norm_num) (by linarith)]
    exact Real.rpow_le_rpow (by linarith) (by linarith) hs
  · rw [abs_of_nonpos hs, Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num), ← Real.mul_rpow (by norm_num) (by linarith)]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) hs

/-- The bounds of `O_a` for a symbol. -/
theorem sym_class {T T' : Type} {e : ℝ} {c : ℕ} {f : Rg → Fam N T T'} (h : SymF lr e c f) :
    ∃ (C : ℝ) (Cq : ℕ → ℝ), 0 ≤ C ∧ (∀ q, 0 ≤ Cq q) ∧ ∀ (R : Rg) τ τ' α β,
      (∀ x, enorm4 x ≤ 1 → |f R τ τ' α β x| ≤ C * (1 + Real.log R.1) ^ (c : ℝ)) ∧
      ∀ (q : ℕ) x, 1 ≤ enorm4 x → ‖iteratedFDeriv ℝ q (f R τ τ' α β) x‖ ≤
        Cq q * enorm4 x ^ (e - q) * (Real.log R.1 + Real.log (2 + enorm4 x)) ^ (c : ℝ) := by
  obtain ⟨K, hK, hb⟩ := h.bound
  have hL : ∀ R : Rg, 1 / 2 ≤ Real.log R.1 := lr_half
  have hle : ∀ x : Dir → ℝ, ‖x‖ ≤ enorm4 x := fun x => by simpa using YMFlow.Lib.Laplace.norm_pow_le_enorm4 x 1
  refine ⟨K 0 * 2 ^ |e| * 2 ^ c, fun q => K q * 2 ^ |e - q|, by have := hK 0; positivity, fun q => by have := hK q; positivity,
    fun R τ τ' α β => ⟨fun x hx => ?_, fun q x hx => ?_⟩⟩
  · have h1 := hb (R, τ, τ', α, β) 0 x
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.cast_zero, sub_zero] at h1
    have h0 := norm_nonneg x
    have h2 := (hle x).trans hx
    have h3 : (1 + ‖x‖) ^ e ≤ 2 ^ |e| := (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_abs_self e)).trans
      (Real.rpow_le_rpow (by linarith) (by linarith) (abs_nonneg e))
    have h4 : Lg (lr R) ‖x‖ ≤ 2 * (1 + Real.log R.1) := by
      have h5 : Real.log (2 + ‖x‖) ≤ 2 + ‖x‖ - 1 := Real.log_le_sub_one_of_pos (by linarith)
      have := hL R
      unfold Lg lr; linarith
    have h6 : (0 : ℝ) ≤ Lg (lr R) ‖x‖ := zero_le_one.trans (one_le_Lg (lr_half R) h0)
    rw [Real.rpow_natCast]
    refine h1.trans ?_
    calc K 0 * (1 + ‖x‖) ^ e * Lg (lr R) ‖x‖ ^ c ≤ K 0 * 2 ^ |e| * (2 * (1 + Real.log R.1)) ^ c :=
          mul_le_mul (mul_le_mul_of_nonneg_left h3 (hK 0)) (pow_le_pow_left₀ h6 h4 c) (by positivity)
            (by have := hK 0; positivity)
      _ = _ := by rw [mul_pow]; ring
  · have h1 := hb (R, τ, τ', α, β) q x
    have h0 := norm_nonneg x
    have h6 : (0 : ℝ) ≤ Lg (lr R) ‖x‖ := zero_le_one.trans (one_le_Lg (lr_half R) h0)
    rw [Real.rpow_natCast]
    refine h1.trans ?_
    calc K q * (1 + ‖x‖) ^ (e - q) * Lg (lr R) ‖x‖ ^ c ≤
        K q * (2 ^ |e - q| * enorm4 x ^ (e - q)) * Lg (lr R) (enorm4 x) ^ c :=
          mul_le_mul (mul_le_mul_of_nonneg_left (wt_rpow hx _) (hK q)) (pow_le_pow_left₀ h6 (Lg_mono h0 (hle x)) c)
            (by positivity) (by have := hK q; positivity)
      _ = _ := by unfold Lg lr; ring

/-- **The families given by symbols are in the class `O_a`.** -/
theorem toClass (h : Rep X b κ κ' a F) : IsClassO X (κ.sites b) (κ'.sites b) (κ.typ b) (κ'.typ b) a F := by
  obtain ⟨c, φ, h1, h2⟩ := h.rep
  choose C Cq hC hCq hb using fun j => sym_class (h1 j)
  have hC1 : ∀ j, C j ≤ ∑ i, C i := fun j => Finset.single_le_sum (f := C) (fun i _ => hC i) (Finset.mem_univ j)
  have hC0 : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => hC i
  refine ⟨h.comm, max c (∑ i, C i), fun q => ∑ i, Cq i q, fun R j τ τ' α β x => if hR : 2 ≤ R then φ j ⟨R, hR⟩ τ τ' α β x else 0,
    fun R hR j => ⟨fun s s' α β hs => ?_, fun s s' α β _ => ?_, fun τ τ' α β => ?_⟩⟩
  · have hl : 1 / 2 ≤ Real.log R := lr_half ⟨R, hR⟩
    refine (le_of_eq (congrArg abs (h2 j ⟨R, hR⟩ s s' α β))).trans (((hb j ⟨R, hR⟩ _ _ α β).1 _ hs).trans ?_)
    exact mul_le_mul ((hC1 j).trans (le_max_right _ _)) (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _))
      (Real.rpow_nonneg (by linarith) _) (hC0.trans (le_max_right _ _))
  · simp only [dif_pos hR]; exact h2 j ⟨R, hR⟩ s s' α β
  · simp only [dif_pos hR]
    refine ⟨(h1 j).smooth (⟨R, hR⟩, τ, τ', α, β), fun q x hx => ((hb j ⟨R, hR⟩ τ τ' α β).2 q x hx).trans ?_⟩
    have hl : 1 ≤ Real.log R + Real.log (2 + enorm4 x) := one_le_Lg (lr_half ⟨R, hR⟩) (zero_le_one.trans hx)
    refine mul_le_mul (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun i => Cq i q) (fun i _ => hCq i q)
      (Finset.mem_univ j)) (Real.rpow_nonneg (zero_le_one.trans hx) _)) (Real.rpow_le_rpow_of_exponent_le hl (le_max_left _ _))
      (Real.rpow_nonneg (by linarith) _) (mul_nonneg (Finset.sum_nonneg fun i _ => hCq i q) (Real.rpow_nonneg (zero_le_one.trans hx) _))

end Rep

end YMFlow.M3.Proofs.Generator
