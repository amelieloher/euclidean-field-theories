module

public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc01
public import YMFlow.Lib.Misc.Misc12
public import YMFlow.Lib.Misc.Misc14
public import YMFlow.Lib.Resolvent.Resolvent03
public import YMFlow.Lib.Resolvent.Resolvent08
public import YMFlow.Lib.Series.Series02
public import YMFlow.Lib.Series.Series06
public import YMFlow.M1.Statements.Gauss
public import YMFlow.M2.Statements.Heat

/-!
# YMFlow.Lib.Graphs.PJ1

Shared by several M1/M2 lemmas, moved unchanged except for the namespace, `private` and the names of
library lemmas, from:
- `YMFlow.M2.Proofs.GraphsBound.Diff`: `eD`, `eD_nonneg`
- `YMFlow.M2.Proofs.GraphsBound.Inputs`: `tupleDiam_le_posDiam`, `wnorm_toForm_le`
- `YMFlow.M2.Proofs.GraphsBound.Out`: `heatConv_of`, `heatKmax_le`, `heatOut_le`
- `YMFlow.M2.Proofs.GraphsBound`: `BkB`, `MdB`, `eDB`, `CaB`, `CbB`, `CB`, `mcB_nonneg`, `BkB_nonneg`, `MdB_nonneg`, `eDB_nonneg`, `CbB_nonneg`, `ctxZ`, …
-/

@[expose] public section

section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.Lib.Graphs

open YMFlow YMFlow.M2

variable {N : ℕ} {Fi Co R : Type}

/-! ## Linearity of the trace, the join and `Sym` -/

/-! ## The context -/

variable [CommRing R] [CoordAbs R] {pos : Fi ⊕ Co → Pt R} {ρ g m t : ℝ} {Γ Γ' : Fi → Fi → ℝ}

/-! ## The recursion -/

/-- The bound of the differences (times `t`). -/
def eD (n : ℕ) (g m M : ℝ) (Bk : ℕ → ℝ) : ℕ → ℝ
  | 0 => M
  | k + 1 => eD n g m M Bk k + (((n : ℝ) + 4) ^ 2 * (g * eD n g m M Bk k + g * Bk k) +
      (n : ℝ) * ((k : ℝ) + 1) * ((n : ℝ) + 3) *
        (((n : ℝ) + 3) ^ 2 * (m * (Bk k * (2 * eD n g m M Bk k + Bk k)))))

theorem eD_nonneg {n : ℕ} {g m M : ℝ} {Bk : ℕ → ℝ} (hg : 0 ≤ g) (hm : 0 ≤ m) (hM : 0 ≤ M)
    (hB : ∀ k, 0 ≤ Bk k) : ∀ k, 0 ≤ eD n g m M Bk k
  | 0 => hM
  | k + 1 => by
    have := eD_nonneg (n := n) hg hm hM hB k
    have := hB k
    simp only [eD]
    positivity

end YMFlow.Lib.Graphs
end
end

section

noncomputable section

open scoped ENNReal NNReal
open Function

namespace YMFlow.Lib.Graphs

open YMFlow YMFlow.M2

variable {N : ℕ}

section generic

variable {X R : Type} [CommRing R] [CoordAbs R] (pos : X → Pt R) (r : ℝ) {d : ℕ}

end generic

/-! ## The outputs as forms -/

theorem tupleDiam_le_posDiam {b : ℕ} (hb : 1 ≤ b) {l : ℕ} (es : Fin l → Link ℤ) :
    tupleDiam es ≤ YMFlow.M2.posDiam (YMFlow.M2.posZ b ∘ Sum.inr) es :=
  Finset.sup_mono_fun fun st _ => YMFlow.Lib.LatticeSym.pdist_le_coarse hb (es st.1).1 (es st.2).1

/-- The norm of the form of a coarse kernel is at most the norm of the kernel at the positions `b y`. -/
theorem wnorm_toForm_le {b : ℕ} (hb : 1 ≤ b) {r : ℝ} (hr : 0 ≤ r) {l : ℕ} (F : CKern (Link ℤ) N l) :
    (CKern.toForm F).wnorm r ≤ YMFlow.M2.kernANorm (YMFlow.M2.posZ b ∘ Sum.inr) r F := by
  refine iSup₂_le fun e i => ?_
  refine le_trans ?_ (YMFlow.Lib.Series.anch_le_kernANorm (YMFlow.M2.posZ b ∘ Sum.inr) r F e i)
  refine ENNReal.tsum_le_tsum fun es => ?_
  refine mul_le_mul' (YMFlow.Lib.Series.ofReal_exp_mono hr le_rfl (tupleDiam_le_posDiam hb es.1)) ?_
  have h := YMFlow.Lib.Misc.norm_toForm_le F es.1
  calc (‖CKern.toForm F es.1‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖CKern.toForm F es.1‖ := by
        exact (ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)).symm
    _ ≤ ENNReal.ofReal (∑ α : Fin l → LieIdx N, |F (fun i => (es.1 i, α i))|) := ENNReal.ofReal_le_ofReal h
    _ = _ := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
        exact Finset.sum_congr rfl fun α _ => (Real.enorm_eq_ofReal_abs _).symm

/-! ## The seeds of two families of input forms -/
end YMFlow.Lib.Graphs
end
end

section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.Lib.Graphs

open YMFlow YMFlow.M2

variable {N : ℕ} {Fi Co R : Type} [DecidableEq Co] [CommRing R] [CoordAbs R] [YMFlow.M2.CoordAbsLaws R]

/-- **Absolute convergence** of the recursion up to the weight `n`. -/
theorem heatConv_of (hO : YMFlow.M2.HeatOps.Stmt N) (pos : Fi ⊕ Co → Pt R) {r g m mS : ℝ} (hr : 0 ≤ r)
    {Γ : Fi → Fi → ℝ} {J : Fi → Co → ℝ} {Y : ℕ → (d : ℕ) → MKern Fi Co N d} (hΓ : ∀ x y, |Γ x y| ≤ g)
    (hm : YMFlow.M2.lineNorm (pos ∘ Sum.inl) (pos ∘ Sum.inl) r Γ ≤ ENNReal.ofReal m)
    (hmS : YMFlow.M2.lineNorm pos (pos ∘ Sum.inr) r (slotS J) ≤ ENNReal.ofReal mS) {n : ℕ} {Bk : ℕ → ℝ}
    (hU : ∀ k, ∀ a ≤ k, ∀ j, 1 ≤ j → j ≤ n → ∀ d, YMFlow.M2.kernANorm pos r (heatU Γ Y j a d) ≤ ENNReal.ofReal (Bk k)) :
    HeatConv Γ J Y n := by
  have hf : ∀ k j a d, a ≤ k → 1 ≤ j → j ≤ n → YMFlow.M2.kernANorm pos r (heatU Γ Y j a d) ≠ ⊤ :=
    fun k j a d ha hj hjn => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hU k a ha j hj hjn d)
  intro j hj hjn k hk d hd
  refine ⟨fun s => (hO.1 Fi Co R pos r g Γ d _ hr hΓ).2 hd (hf k j k _ le_rfl hj hjn) s,
    fun s => (hO.2.2.1 Fi Co R pos r J d _ hr).2 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmS)
      (hf k j k _ le_rfl hj hjn) s, fun i hi hij a ha p s => ?_⟩
  exact (hO.2.1 Fi Co R pos r Γ p (d - p) d (by omega) _ _ hr).2 hd
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hm) (hf k i a _ ha hi (by omega))
    (hf k (j - i) (k - a) _ (by omega) (by omega) (by omega)) s

theorem heatKmax_le {j n : ℕ} (hjn : j ≤ n) : heatKmax j ≤ 2 * n := by
  unfold heatKmax; omega

/-- The norm of `heatOut`. -/
theorem heatOut_le (hO : YMFlow.M2.HeatOps.Stmt N) (pos : Fi ⊕ Co → Pt R) {r mS B : ℝ} (hr : 0 ≤ r) (hmS0 : 0 ≤ mS)
    (hB0 : 0 ≤ B) {Γ : Fi → Fi → ℝ} {J : Fi → Co → ℝ} {Y : ℕ → (d : ℕ) → MKern Fi Co N d}
    (hmS : YMFlow.M2.lineNorm pos (pos ∘ Sum.inr) r (slotS J) ≤ ENNReal.ofReal mS) {j l Kc : ℕ} (hK : heatKmax j ≤ Kc)
    (hU : ∀ a ≤ Kc, YMFlow.M2.kernANorm pos r (heatU Γ Y j a l) ≤ ENNReal.ofReal B) :
    YMFlow.M2.kernANorm (pos ∘ Sum.inr) r (heatOut Γ J Y j l) ≤
      ENNReal.ofReal ((l.factorial : ℝ) * (((Kc : ℝ) + 1) * (mS ^ l * B))) := by
  have hl : (0 : ℝ) ≤ l.factorial := by positivity
  refine (YMFlow.Lib.Resolvent.kernANorm_smul_le _ r _ _).trans ?_
  rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg hl, ENNReal.ofReal_mul hl]
  refine mul_le_mul' le_rfl ((YMFlow.Lib.Resolvent.kernANorm_sum_card_le _ r _ _ (β := mS ^ l * B) fun k hk => ?_).trans ?_)
  · have hk' : k ≤ Kc := by have := Finset.mem_range.1 hk; omega
    refine ((hO.2.2.1 Fi Co R pos r J l _ hr).1.trans (mul_le_mul' (pow_le_pow_left' hmS l) (hU k hk'))).trans ?_
    rw [← ENNReal.ofReal_pow hmS0, ← ENNReal.ofReal_mul (by positivity)]
  · refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [Finset.card_range]
    exact_mod_cast (by omega : heatKmax j + 1 ≤ Kc + 1)

/-! ## The line sums of `slotS J - slotS J'` on `ℤ⁴` -/

end YMFlow.Lib.Graphs
end
end

section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.Lib.Graphs

open YMFlow YMFlow.M2

variable {N : ℕ} {ε : ℝ}

/-- The bounds of the kernels of the recursion. -/
def BkB (n : ℕ) (c₁ C₁ r M₀ : ℝ) (k : ℕ) : ℝ := YMFlow.Lib.Resolvent.bnd n C₁ (YMFlow.Lib.Misc.mc c₁ C₁ r) M₀ k

/-- The bound of the seeds of the difference of the input forms. -/
def MdB (N n : ℕ) : ℝ := (((Fintype.card (LieIdx N) : ℕ) : ℝ) + 1) ^ (n + 2)

/-- The bounds of the differences of the kernels. -/
def eDB (N n : ℕ) (c₁ C₁ r M₀ : ℝ) (k : ℕ) : ℝ := eD n C₁ (YMFlow.Lib.Misc.mc c₁ C₁ r) (MdB N n) (BkB n c₁ C₁ r M₀) k

/-- The constant of the bound of the outputs. -/
def CaB (n : ℕ) (c₁ C₁ r M₀ : ℝ) : ℝ :=
  ((n + 2).factorial : ℝ) * ((((2 * n : ℕ) : ℝ) + 1) * ((1 + YMFlow.Lib.Misc.mc c₁ C₁ r) ^ (n + 2) * BkB n c₁ C₁ r M₀ (2 * n)))

/-- The constant of the bound of the differences of the outputs. -/
def CbB (N n : ℕ) (c₁ C₁ r M₀ : ℝ) : ℝ :=
  ((n + 2).factorial : ℝ) * ((((2 * n : ℕ) : ℝ) + 1) * ((1 + YMFlow.Lib.Misc.mc c₁ C₁ r) ^ (n + 2) * eDB N n c₁ C₁ r M₀ (2 * n) +
    ((n : ℝ) + 2) * (YMFlow.Lib.Misc.mc c₁ C₁ r * (2 * (1 + YMFlow.Lib.Misc.mc c₁ C₁ r)) ^ (n + 2)) * BkB n c₁ C₁ r M₀ (2 * n)))

/-- The constant `C` of the statement. -/
def CB (N n : ℕ) (c₁ C₁ r M₀ : ℝ) : ℝ := CaB n c₁ C₁ r M₀ + CbB N n c₁ C₁ r M₀ + 1

theorem mcB_nonneg {c₁ C₁ r : ℝ} (hC : 0 ≤ C₁) : 0 ≤ YMFlow.Lib.Misc.mc c₁ C₁ r := by
  have := YMFlow.Lib.Misc.Sp_nonneg (c₁ - r); unfold YMFlow.Lib.Misc.mc; positivity

theorem BkB_nonneg {n : ℕ} {c₁ C₁ r M₀ : ℝ} (hC : 0 ≤ C₁) (hM : 0 ≤ M₀) (k : ℕ) : 0 ≤ BkB n c₁ C₁ r M₀ k :=
  YMFlow.Lib.Resolvent.bnd_nonneg hC (mcB_nonneg hC) hM k

theorem MdB_nonneg (N n : ℕ) : 0 ≤ MdB N n := by unfold MdB; positivity

theorem eDB_nonneg {n : ℕ} {c₁ C₁ r M₀ : ℝ} (hC : 0 ≤ C₁) (hM : 0 ≤ M₀) (k : ℕ) : 0 ≤ eDB N n c₁ C₁ r M₀ k :=
  eD_nonneg hC (mcB_nonneg hC) (MdB_nonneg N n) (BkB_nonneg hC hM) k

theorem CbB_nonneg {n : ℕ} {c₁ C₁ r M₀ : ℝ} (hC : 0 ≤ C₁) (hM : 0 ≤ M₀) : 0 ≤ CbB N n c₁ C₁ r M₀ := by
  have := mcB_nonneg (c₁ := c₁) (r := r) hC
  have := BkB_nonneg (n := n) (c₁ := c₁) (r := r) hC hM (2 * n)
  have := eDB_nonneg (N := N) (n := n) (c₁ := c₁) (r := r) hC hM (2 * n)
  unfold CbB; positivity

/-- The covariance and the substitution map of a kernel of the class, at the rate `r < c₁`. -/
theorem ctxZ (K : Construction N ε) {η ν c₁ C₁ r : ℝ} (hc₁ : 0 < c₁) (hrc : r < c₁) {Kq : Kern}
    (hFb : Fluctuation.Body K.params η ν c₁ C₁ Kq) :
    0 ≤ C₁ ∧ (∀ x y, |gammaZ K Kq x y| ≤ C₁) ∧
      YMFlow.M2.lineNorm (YMFlow.M2.posZ K.b ∘ Sum.inl) (YMFlow.M2.posZ K.b ∘ Sum.inl) r (gammaZ K Kq) ≤ ENNReal.ofReal (YMFlow.Lib.Misc.mc c₁ C₁ r) ∧
      YMFlow.M2.lineNorm (YMFlow.M2.posZ K.b) (YMFlow.M2.posZ K.b ∘ Sum.inr) r (slotS (jZ K Kq)) ≤ ENNReal.ofReal (1 + YMFlow.Lib.Misc.mc c₁ C₁ r) := by
  have hI := hFb.1
  have hneg : ∀ e e' : Link ℤ, -(c₁ * (ldist e e' : ℝ)) ≤ 0 := fun e e' => by
    have := mul_nonneg hc₁.le (Nat.cast_nonneg (α := ℝ) (ldist e e')); linarith
  have hb : K.b ≠ 0 := by have := K.three_le_b; omega
  exact ⟨YMFlow.Lib.Series.nonneg_C₁ hI, fun x y => YMFlow.Lib.Series.abs_le_of_decay hneg hI.2.2.2.1 x.1 y.1, YMFlow.Lib.Series.lineNorm_gam_le hrc hI.2.2.2.1,
    YMFlow.Lib.Series.lineNorm_slotS_le hb hrc hI.2.2.2.2.1⟩

/-- The kernels of the recursion are bounded. -/
theorem ubound (hO : YMFlow.M2.HeatOps.Stmt N) {K : Construction N ε} (hV : YMFlow.M2.Vertices.Stmt N ε K) {n : ℕ}
    {η ν c₁ C₁ r M₀ : ℝ} (hc₁ : 0 < c₁) (hr : 0 ≤ r) (hrc : r < c₁) (hM₀ : 0 ≤ M₀)
    (hseed : ∀ (H : HaarChart N) (q : ℕ) (G : ℕ → (l : ℕ) → Form N l), YMFlow.M2.GraphsInput q n η ν G →
      ∀ j, 1 ≤ j → j ≤ n → ∀ d, YMFlow.M2.kernANorm (YMFlow.M2.posZ K.b) r (seedZ K H q G j d) ≤ ENNReal.ofReal M₀)
    {H : HaarChart N} {q : ℕ} {Kq : Kern} {G : ℕ → (l : ℕ) → Form N l}
    (hFb : Fluctuation.Body K.params η ν c₁ C₁ Kq) (hG : YMFlow.M2.GraphsInput q n η ν G) :
    ∀ k, ∀ a ≤ k, ∀ j, 1 ≤ j → j ≤ n → ∀ d,
      YMFlow.M2.kernANorm (YMFlow.M2.posZ K.b) r (heatU (gammaZ K Kq) (seedZ K H q G) j a d) ≤ ENNReal.ofReal (BkB n c₁ C₁ r M₀ k) := by
  obtain ⟨hC, hΓ, hm, -⟩ := ctxZ K hc₁ hrc hFb
  exact YMFlow.Lib.Resolvent.norm_heatU hO (YMFlow.M2.posZ K.b) hr hC (mcB_nonneg hC) hM₀ _ hΓ hm (hV.1 H q G).1 n (hseed H q G hG)

theorem out_le {n l : ℕ} (hl : l ≤ n + 2) {mS B : ℝ} (hmS : 1 ≤ mS) (hB : 0 ≤ B) :
    (l.factorial : ℝ) * ((((2 * n : ℕ) : ℝ) + 1) * (mS ^ l * B)) ≤
      ((n + 2).factorial : ℝ) * ((((2 * n : ℕ) : ℝ) + 1) * (mS ^ (n + 2) * B)) := by
  have h1 : (l.factorial : ℝ) ≤ (n + 2).factorial := by exact_mod_cast Nat.factorial_le hl
  have h2 : mS ^ l ≤ mS ^ (n + 2) := pow_le_pow_right₀ hmS hl
  gcongr

/-- **Part (i) of `PartBounds`**: absolute convergence and the bound of the outputs. -/
theorem partA (hO : YMFlow.M2.HeatOps.Stmt N) {K : Construction N ε} (hV : YMFlow.M2.Vertices.Stmt N ε K) {n : ℕ}
    {η ν c₁ C₁ r M₀ : ℝ} (hc₁ : 0 < c₁) (hr : 0 ≤ r) (hrc : r < c₁) (hM₀ : 0 ≤ M₀)
    (hseed : ∀ (H : HaarChart N) (q : ℕ) (G : ℕ → (l : ℕ) → Form N l), YMFlow.M2.GraphsInput q n η ν G →
      ∀ j, 1 ≤ j → j ≤ n → ∀ d, YMFlow.M2.kernANorm (YMFlow.M2.posZ K.b) r (seedZ K H q G j d) ≤ ENNReal.ofReal M₀)
    {H : HaarChart N} {q : ℕ} {Kq : Kern} {G : ℕ → (l : ℕ) → Form N l}
    (hFb : Fluctuation.Body K.params η ν c₁ C₁ Kq) (hG : YMFlow.M2.GraphsInput q n η ν G) :
    HeatConvZ K H q Kq G n ∧ ∀ h l, 1 ≤ l → 1 ≤ l + 2 * h - 2 → l + 2 * h - 2 ≤ n →
      (GprimeZ K H q Kq G h l).wnorm r ≤ ENNReal.ofReal (CB N n c₁ C₁ r M₀) := by
  obtain ⟨hC, hΓ, hm, hmS⟩ := ctxZ K hc₁ hrc hFb
  have hU := ubound hO hV hc₁ hr hrc hM₀ hseed (H := H) hFb hG
  refine ⟨⟨heatConv_of hO (YMFlow.M2.posZ K.b) hr hΓ hm hmS hU, hV.2.1 H n⟩, fun h l hl h1 h2 => ?_⟩
  have hb : 1 ≤ K.b := by have := K.three_le_b; omega
  rw [YMFlow.Lib.Misc.GprimeZ_eq hl h1]
  have hmc := mcB_nonneg (c₁ := c₁) (r := r) hC
  have hB := BkB_nonneg (n := n) (c₁ := c₁) (r := r) hC hM₀ (2 * n)
  refine (wnorm_toForm_le hb hr _).trans ((heatOut_le hO (YMFlow.M2.posZ K.b) hr (by linarith) hB hmS
    (heatKmax_le h2) fun a ha => hU (2 * n) a ha _ h1 h2 l).trans (ENNReal.ofReal_le_ofReal ?_))
  refine (out_le (by omega) (by linarith) hB).trans ?_
  have := CbB_nonneg (N := N) (n := n) (c₁ := c₁) (r := r) hC hM₀
  unfold CB CaB
  linarith

end YMFlow.Lib.Graphs
end
end
