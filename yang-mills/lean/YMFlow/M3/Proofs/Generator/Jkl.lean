module

public import YMFlow.M3.Proofs.Generator.Blk
public import YMFlow.M3.Proofs.Generator.Step

/-!
# l.generator, helper: local covariant kernels, and the classes in the ring

A covariant kernel of finite range decays exponentially in transport frames (`jk_range`). `RG` is the class `O_a` for
the elements of the ring of the five label spaces: it is closed under the products with the local covariant kernels.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Generator

open YMFlow YMFlow.M3 YMFlow.Lib.Ward YMFlow.Lib.Taylor

variable {N b : ℕ} {X : Lie N} {κ κ' κ₀ : JSpace} {a a' : ℤ}

theorem off_fin (hb : 1 ≤ b) : (Set.range (cellOffZ b)).Finite := by
  have h0 : (0 : ℤ) < b := by exact_mod_cast hb
  refine (Set.finite_Icc (0 : Pt ℤ) fun _ => (b : ℤ)).subset ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨fun i => Int.emod_nonneg _ h0.ne', fun i => (Int.emod_lt_of_pos _ h0).le⟩

/-- The types of the labels of a space are finitely many. -/
theorem typ_fin (hb : 1 ≤ b) (κ : JSpace) : (Set.range (κ.typ b)).Finite := by
  have h1 : ((Set.univ : Set Bool) ×ˢ ((Set.range (cellOffZ b) ∪ {0}) ×ˢ (Set.univ : Set (Option Dir)))).Finite :=
    Set.finite_univ.prod (((off_fin hb).union (Set.finite_singleton _)).prod Set.finite_univ)
  refine h1.subset ?_
  rintro _ ⟨s, rfl⟩
  refine ⟨trivial, ?_, trivial⟩
  cases κ with
  | joint => cases s with
    | inl e => exact Or.inl ⟨_, rfl⟩
    | inr e => exact Or.inr rfl
  | fineL => exact Or.inl ⟨_, rfl⟩
  | coarseL => exact Or.inr rfl
  | fineP => exact Or.inl ⟨_, rfl⟩
  | coarseP => exact Or.inr rfl

/-- **A covariant kernel of finite range is a local covariant kernel.** -/
theorem jk_range (hb : 1 ≤ b) {F : TKer N κ.Ty κ'.Ty} (hM : F.CommMagnetic X (κ.sites b) (κ'.sites b)) (hC : F.CommColourX X)
    {r : ℝ} (hr : ∀ n s s', r < enorm4 ((κ.sites b).pos s - (κ'.sites b).pos s') → F n s s' = 0) : Jk X b κ κ' F := by
  have h0 : ∀ s s', r < enorm4 ((κ.sites b).pos s - (κ'.sites b).pos s') → ∀ j : Fin 3,
      fc X (κ.sites b) (κ'.sites b) F j s s' = 0 := fun s s' h j => by
    have e : (fun t => F.frame X (κ.sites b) (κ'.sites b) t s s') = fun _ => 0 := by
      funext t
      unfold TKer.frame TKer.eval
      rw [Finset.sum_eq_zero fun n _ => by rw [hr n s s' h, smul_zero], mul_zero]
    unfold fc
    rw [e]
    funext α β
    exact taylorCoeff_zero_fun _
  have h1 : ∀ s, ∃ B : ℝ, ∀ (j : Fin 3) s' α β, |fc X (κ.sites b) (κ'.sites b) F j s s' α β| ≤ B := fun s => by
    obtain ⟨B, hB⟩ := (((finite_wt (YMFlow.Lib.Ward.isWt_sites (N := N) hb κ') (1 + enorm4 ((κ.sites b).pos s) + |r|)).prod
      (Set.finite_univ (α := Fin 3 × LieIdx N))).image fun p => |fc X (κ.sites b) (κ'.sites b) F p.2.1 s p.1.1 p.2.2 p.1.2|).bddAbove
    refine ⟨max 0 B, fun j s' α β => ?_⟩
    by_cases h : r < enorm4 ((κ.sites b).pos s - (κ'.sites b).pos s')
    · rw [h0 s s' h]; simp
    · have h2 : enorm4 ((κ'.sites b).pos s') ≤ enorm4 ((κ.sites b).pos s) + enorm4 ((κ.sites b).pos s - (κ'.sites b).pos s') := by
        have := enorm4_add_le ((κ.sites b).pos s) (-((κ.sites b).pos s - (κ'.sites b).pos s'))
        rw [enorm4_neg] at this
        rwa [neg_sub, add_sub_cancel] at this
      have h3 := hB ⟨((s', β), (j, α)), ⟨by
        show 1 + enorm4 ((κ'.sites b).pos s') ≤ _
        linarith [not_lt.1 h, le_abs_self r], trivial⟩, rfl⟩
      exact le_trans h3 (le_max_right _ _)
  choose B hB using h1
  haveI := (typ_fin hb κ).to_subtype
  let rp : Set.range (κ.typ b) → κ.Ty := fun τ => τ.2.choose
  have hrp : ∀ τ, κ.typ b (rp τ) = τ := fun τ => τ.2.choose_spec
  obtain ⟨B0, hB0⟩ := (Set.finite_range fun τ => B (rp τ)).bddAbove
  refine ⟨exp_range B0 r (fun j s s' α β => ?_) fun j s s' h => ?_, hM, hC⟩
  · obtain ⟨s₁, -, -, e3⟩ := YMFlow.Lib.Resolvent.fc_rep hb hM hC (s₀ := rp ⟨_, s, rfl⟩) (hrp ⟨_, s, rfl⟩).symm s'
    rw [e3 j]
    exact (hB _ j s₁ α β).trans (hB0 ⟨_, rfl⟩)
  · by_contra hc
    exact h (h0 s s' (not_le.1 hc) j)

/-- The kernel of a map of the labels which keeps the positions. -/
theorem jk_em (hb : 1 ≤ b) (f : κ'.Ty → κ.Ty) (hf : ∀ s, (κ.sites b).pos (f s) = (κ'.sites b).pos s)
    (hs : ∀ u s, f ((κ'.sites b).shift u s) = (κ.sites b).shift u (f s)) : Jk X b κ κ' (em f : TKer N κ.Ty κ'.Ty) := by
  obtain ⟨h1, h2⟩ := (rep_em (N := N) (X := X) (a := 0) f hf hs hb).comm 2 le_rfl
  refine jk_range hb h1 h2 (r := 0) fun n s s' h => ?_
  refine if_neg fun h' => ?_
  rw [h'.2, hf, sub_self] at h
  exact absurd h (by simp [enorm4, esq])

theorem jk_iF (hb : 1 ≤ b) : Jk X b .joint .fineL (iFk N) := jk_em hb _ (fun _ => rfl) fun _ _ => rfl

theorem jk_iC (hb : 1 ≤ b) : Jk X b .joint .coarseL (iCk N) := jk_em hb _ (fun _ => rfl) fun _ _ => rfl

theorem cz_pos (hb : 1 ≤ b) (y : Pt ℤ) : (b : ℝ)⁻¹ • ptR (coarseZ b y) = ptR y := by
  have h0 : (b : ℝ) ≠ 0 := by positivity
  funext i
  simp only [ptR, coarseZ, Pi.smul_apply, smul_eq_mul]
  push_cast
  field_simp

theorem jk_cz (hb : 1 ≤ b) : Jk X b .fineP .coarseP (em (coarseZ b) : TKer N (Pt ℤ) (Pt ℤ)) :=
  jk_em hb _ (fun y => cz_pos hb y) fun u y => by
    funext i
    show (b : ℤ) * (y i + u i) = b * y i + b * u i
    ring

theorem jk_restr (hb : 1 ≤ b) : Jk X b .coarseP .fineP (M3.Joint.restrZ b : TKer N (Pt ℤ) (Pt ℤ)) := by
  rw [restrZ_eq]; exact (jk_cz hb).adj hb

/-! ## The classes in the ring -/

/-- The elements of the ring given by a family of the class `O_a`. -/
def RG (X : Lie N) (b : ℕ) [Fact (1 ≤ b)] (κ κ' : JSpace) (a : ℤ) (x : ℝ → Om (wL N b)) : Prop :=
  ∃ F : ℝ → TKer N κ.Ty κ'.Ty, Rep X b κ κ' a F ∧ ∀ R : ℝ, 2 ≤ R → x R = oG b κ κ' (F R)

section RG

variable [hb : Fact (1 ≤ b)] {x y : ℝ → Om (wL N b)}

theorem Rep.rg {F : ℝ → TKer N κ.Ty κ'.Ty} (h : Rep X b κ κ' a F) : RG X b κ κ' a fun R => oG b κ κ' (F R) :=
  ⟨F, h, fun _ _ => rfl⟩

theorem RG.rep (h : RG X b κ κ' a x) {F : ℝ → TKer N κ.Ty κ'.Ty} (hF : ∀ R : ℝ, 2 ≤ R → GT b κ κ' (F R))
    (hx : ∀ R : ℝ, 2 ≤ R → oG b κ κ' (F R) = x R) : Rep X b κ κ' a F := by
  obtain ⟨G, hG, h1⟩ := h
  exact hG.congr fun R hR => oG_inj (hF R hR) (hG.gt hR) ((hx R hR).trans (h1 R hR))

theorem RG.congr (h : RG X b κ κ' a x) (hx : ∀ R : ℝ, 2 ≤ R → y R = x R) : RG X b κ κ' a y := by
  obtain ⟨G, hG, h1⟩ := h
  exact ⟨G, hG, fun R hR => (hx R hR).trans (h1 R hR)⟩

theorem RG.add (h : RG X b κ κ' a x) (h' : RG X b κ κ' a y) : RG X b κ κ' a fun R => x R + y R := by
  obtain ⟨F, hF, h1⟩ := h
  obtain ⟨G, hG, h2⟩ := h'
  exact ⟨_, hF.add hG, fun R hR => by beta_reduce; rw [h1 R hR, h2 R hR, oG_add (hF.gt hR) (hG.gt hR)]⟩

theorem RG.neg (h : RG X b κ κ' a x) : RG X b κ κ' a fun R => -x R := by
  obtain ⟨F, hF, h1⟩ := h
  exact ⟨_, hF.neg, fun R hR => by beta_reduce; rw [h1 R hR, oG_neg (hF.gt hR)]⟩

theorem RG.sub (h : RG X b κ κ' a x) (h' : RG X b κ κ' a y) : RG X b κ κ' a fun R => x R - y R :=
  (h.add h'.neg).congr fun _ _ => sub_eq_add_neg _ _

variable (hC : Compositions.Stmt N) (hX : ‖X‖ = 1)
include hC hX

theorem RG.l (h : RG X b κ₀ κ' a x) {J : TKer N κ.Ty κ₀.Ty} (hJ : Jk X b κ κ₀ J) :
    RG X b κ κ' a fun R => oL b κ κ₀ J * x R := by
  obtain ⟨F, hF, h1⟩ := h
  exact ⟨_, hJ.mul_l hC hX hb.1 hF, fun R hR => by beta_reduce; rw [h1 R hR, oLG_mul hJ.lt (hF.gt hR)]⟩

theorem RG.r (h : RG X b κ' κ₀ a x) {J : TKer N κ.Ty κ₀.Ty} (hJ : Jk X b κ κ₀ J) :
    RG X b κ' κ a fun R => x R * (oL b κ κ₀ J).st := by
  obtain ⟨F, hF, h1⟩ := h
  exact ⟨_, hJ.mul_r hC hX hb.1 hF, fun R hR => by beta_reduce; rw [h1 R hR, st_oL hJ.lt, oGL_mul (hF.gt hR) hJ.lt.adj]⟩

end RG

end YMFlow.M3.Proofs.Generator
