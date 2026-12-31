module

public import YMFlow.M2.Statements.Heat
public import YMFlow.M2.Proofs.GraphsChange.Fine
import YMFlow.Lib.OneStep.OneStep02

/-!
# GraphsChange: what l.graphs (i) gives about `S_J` at time `0`

* `subst_zero`: for the input `0`, `S_J Sym Y_{j,d}` converges absolutely (`HeatConvZ` of l.graphs (i));
* `jmap_col`: every column of `J` is in `ℓ^l` — l.graphs (i) for the input which is the diagonal form
  `es ↦ [all es_i equal] ∏_i ⟨u_α, ·⟩` at `(h,l)` (symmetric, translation invariant, of norm `≤ 1 ≤ η⁻¹`), minus the
  input `0`, restricted to the diagonal tuples of fine links.

`wnorm_zero` is copied from `M2/Proofs/GraphsTorus/Inputs.lean`.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.GraphsChange

open YMFlow YMFlow.M2 Function

variable {N : ℕ} {ε : ℝ}

theorem one_le_ofReal_inv {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) : (1 : ℝ≥0∞) ≤ ENNReal.ofReal η⁻¹ :=
  ENNReal.one_le_ofReal.2 ((one_le_inv₀ hη).2 hη1)

theorem graphsInput_zero (q n : ℕ) (η ν : ℝ) :
    GraphsInput q n η ν (fun _ _ => (0 : Form N _)) := fun _ _ _ _ _ _ =>
  ⟨fun _ _ _ => rfl, fun _ _ => rfl, by rw [Lib.OneStep.wnorm_zero]; exact zero_le⟩

/-- `heatU` at time `0` converges under `S_J` for every input of l.graphs (i). -/
theorem subst_heatU_zero {K : Construction N ε} (hGB : GraphsBound.Stmt N ε K) {η ν : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1) (hν : 0 < ν) (H : HaarChart N) (q : ℕ) {Kq : Kern} (hK : InClass η ν Kq)
    {G : ℕ → (l : ℕ) → Form N l} {j d : ℕ} (hG : GraphsInput q j η ν G) (hj : 1 ≤ j) (hd : 1 ≤ d)
    (s : Fin d → Link ℤ × LieIdx N) :
    (MKern.sym (seedZ K H q G j d)).SubstSummable (jZ K Kq) s := by
  obtain ⟨ν', C, -, hB, -⟩ := hGB.2 j η ν hη hη1 hν
  have := ((hB H q Kq G hK hG).1.1 j hj le_rfl 0 (Nat.zero_le _) d hd).2.1 s
  rwa [heatU_zero _ _ _ _ (by omega)] at this

/-- The monomial `∏_i ⟨u_α, X_i⟩`. -/
def basisMono (α : LieIdx N) (l : ℕ) : ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin l) ℝ).compContinuousLinearMap fun _ => innerSL ℝ (lieBasis N α)

theorem basisMono_apply (α : LieIdx N) (l : ℕ) (X : Fin l → Lie N) :
    basisMono α l X = ∏ i, inner ℝ (lieBasis N α) (X i) := by
  simp only [basisMono, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply, innerSL_apply_apply]

theorem norm_basisMono_le (α : LieIdx N) (l : ℕ) : ‖basisMono α l‖ ≤ 1 := by
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans (le_of_eq ?_)
  simp only [innerSL_apply_norm, OrthonormalBasis.norm_eq_one, Finset.prod_const_one, mul_one]
  exact ContinuousMultilinearMap.norm_mkPiAlgebra

/-- The diagonal form `es ↦ [all es_i equal] ∏_i ⟨u_α, ·⟩`. -/
def diagForm (α : LieIdx N) (l : ℕ) : Form N l := fun es =>
  if ∀ i i', es i = es i' then basisMono α l else 0

theorem diagForm_isSymm (α : LieIdx N) (l : ℕ) : (diagForm α l).IsSymm := by
  intro σ es X
  have hc : (∀ i i', (es ∘ σ) i = (es ∘ σ) i') ↔ ∀ i i', es i = es i' :=
    ⟨fun h i i' => by simpa using h (σ.symm i) (σ.symm i'), fun h i i' => h (σ i) (σ i')⟩
  unfold diagForm
  by_cases h : ∀ i i', es i = es i'
  · rw [if_pos (hc.2 h), if_pos h, basisMono_apply, basisMono_apply]
    exact Equiv.prod_comp σ (fun i => inner ℝ (lieBasis N α) (X i))
  · rw [if_neg (fun h' => h (hc.1 h')), if_neg h]
    rfl

theorem diagForm_transInv (α : LieIdx N) (l : ℕ) : (diagForm α l).TransInv := by
  intro x es
  have hc : (∀ i i', (((es i).1 + x, (es i).2) : Link ℤ) = ((es i').1 + x, (es i').2)) ↔
      ∀ i i', es i = es i' := by
    refine ⟨fun h i i' => ?_, fun h i i' => by rw [h i i']⟩
    have := h i i'
    simp only [Prod.mk.injEq, add_left_inj] at this
    exact Prod.ext this.1 this.2
  unfold diagForm
  by_cases h : ∀ i i', es i = es i'
  · rw [if_pos (hc.2 h), if_pos h]
  · rw [if_neg (fun h' => h (hc.1 h')), if_neg h]

theorem tupleDiam_const {l : ℕ} (e : Link ℤ) : tupleDiam (fun _ : Fin l => e) = 0 := by
  simp [tupleDiam, ldist, pdist, CoordAbs.cabs]

theorem wnorm_diagForm_le (α : LieIdx N) (l : ℕ) (ν : ℝ) : (diagForm α l).wnorm ν ≤ 1 := by
  refine iSup₂_le fun e i => ?_
  rw [tsum_eq_single ⟨fun _ => e, rfl⟩]
  · simp only [tupleDiam_const, Nat.cast_zero, mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul]
    unfold diagForm
    rw [if_pos (fun _ _ => rfl), ENNReal.coe_le_one_iff, ← NNReal.coe_le_one, coe_nnnorm]
    exact norm_basisMono_le α l
  · intro es hes
    have h : ¬ ∀ i i', es.1 i = es.1 i' := fun h =>
      hes (Subtype.ext (funext fun i' => (h i' i).trans es.2))
    unfold diagForm
    rw [if_neg h, @nnnorm_zero (ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ) _]
    simp

/-- The input with the diagonal form at `(h,l)` and `0` elsewhere. -/
def diagInput (α : LieIdx N) (h l : ℕ) : ℕ → (l' : ℕ) → Form N l' := fun h' l' =>
  if h' = h ∧ l' = l then diagForm α l' else 0

theorem graphsInput_diag (α : LieIdx N) (q n h l : ℕ) {η : ℝ} (ν : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) :
    GraphsInput q n η ν (diagInput α h l) := by
  intro h' _ l' _ _ _
  unfold diagInput
  split_ifs
  · exact ⟨diagForm_isSymm α l', diagForm_transInv α l',
      (wnorm_diagForm_le α l' ν).trans (one_le_ofReal_inv hη hη1)⟩
  · exact ⟨fun _ _ _ => rfl, fun _ _ => rfl, by rw [Lib.OneStep.wnorm_zero]; exact zero_le⟩

/-- The seed of weight `j = l + 2h - 2` in degree `l` is the seed of the input `0` plus `(l!)⁻¹` times the fine
kernel of `G_{h,l}`. -/
theorem seed_top (K : Construction N ε) (H : HaarChart N) (q : ℕ) (G : ℕ → (l : ℕ) → Form N l) {h l : ℕ}
    (hhq : h ≤ q) (hl : 2 ≤ l) (t : Fin l → MSlot (FineZ K.b) (Link ℤ) N) :
    seedZ K H q G (l + 2 * h - 2) l t = seedZ K H q (fun _ _ => 0) (l + 2 * h - 2) l t +
      (l.factorial : ℝ)⁻¹ * fineSlots (Co := Link ℤ) ((G h l).fineCoordZ K.b) t := by
  rw [seedZ_split, if_pos ⟨hl, by omega, by omega, by omega⟩, show (l + 2 * h - 2 + 2 - l) / 2 = h by omega]

theorem symSeed_top (K : Construction N ε) (H : HaarChart N) (q : ℕ) (G : ℕ → (l : ℕ) → Form N l) {h l : ℕ}
    (hhq : h ≤ q) (hl : 2 ≤ l) (hsym : (G h l).IsSymm) (t : Fin l → MSlot (FineZ K.b) (Link ℤ) N) :
    (seedZ K H q G (l + 2 * h - 2) l).sym t = (seedZ K H q (fun _ _ => 0) (l + 2 * h - 2) l).sym t +
      (l.factorial : ℝ)⁻¹ * fineSlots (Co := Link ℤ) ((G h l).fineCoordZ K.b) t := by
  rw [sym_congr_add _ (seed_top K H q G hhq hl) t, sym_fineSlots hsym]

/-- **Every column of `J` is in `ℓ^l`** (from l.graphs (i) with the diagonal input). -/
theorem jmap_col {K : Construction N ε} (hGB : GraphsBound.Stmt N ε K) {η ν : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hν : 0 < ν) (H : HaarChart N) {q : ℕ} {Kq : Kern} (hK : InClass η ν Kq) {h l : ℕ} (hhq : h ≤ q)
    (hl : 2 ≤ l) (hj : 1 ≤ l + 2 * h - 2) (α : LieIdx N) (f : Link ℤ) :
    Summable fun e => |Kq.jmap K.params e f| ^ l := by
  have hD : diagInput α h l h l = diagForm α l := if_pos ⟨rfl, rfl⟩
  let s : Fin l → Link ℤ × LieIdx N := fun _ => (f, α)
  have h1 := subst_heatU_zero hGB hη hη1 hν H q hK (graphsInput_diag α q (l + 2 * h - 2) h l ν hη hη1) hj
    (by omega) s
  have h0 := subst_heatU_zero hGB hη hη1 hν H q hK (graphsInput_zero q (l + 2 * h - 2) η ν) hj (by omega) s
  have hfs : (fineSlots (Co := Link ℤ) ((diagForm α l).fineCoordZ K.b)).SubstSummable (jZ K Kq) s := by
    refine substSummable_of_add (jZ K Kq) (c := (l.factorial : ℝ)⁻¹) (by positivity) (fun t => ?_) s h1 h0
    rw [symSeed_top K H q _ hhq hl (by rw [hD]; exact diagForm_isSymm α l) t, hD]
  unfold MKern.SubstSummable at hfs
  have hd : Injective (fun x : FineZ K.b => inlT (fun _ : Fin l => x)) := fun x y hxy =>
    Sum.inl_injective (congrFun hxy ⟨0, by omega⟩)
  have h3 : Summable fun x : FineZ K.b => |Kq.jmap K.params x.1 f| ^ l := by
    refine (hfs.comp_injective hd).congr fun x => ?_
    simp only [comp_apply, substTerm_inlT]
    unfold diagForm
    rw [if_pos (show ∀ i i' : Fin l, valT (fun _ : Fin l => x) i = valT (fun _ : Fin l => x) i' from
      fun _ _ => rfl), basisMono_apply]
    simp [valT, s, abs_pow]
  refine (Subtype.val_injective.summable_iff (fun e he => ?_)).1 h3
  have : inTree K.b e := by
    by_contra hn
    exact he ⟨⟨e, hn⟩, rfl⟩
  rw [jmap_tree K Kq this, abs_zero, zero_pow (by omega)]

end YMFlow.M2.Proofs.GraphsChange
