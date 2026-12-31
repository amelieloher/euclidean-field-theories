module

public import YMFlow.M3.Proofs.Annulus.Perm3
public import YMFlow.Lib.Taylor.Taylor06
public import YMFlow.Lib.Taylor.Taylor19

/-!
# l.annulus, helper: the leading terms are the cubic graph `𝔙_x` (B:988-992)

At a point `x`, with lines `L_c(t, y)` smooth in `(t, y)` and functions `g_{qrδ}` equal to `c₀[t²]gL` near
`(x, 0, 0)`: `Σ_{q,r,δ} 𝔠(q)𝔠(r) lead g_{qrδ}(x)(m(δ₁), m(δ₂)) = -2c₀Σ_τ 𝔙_x(L ∘ τ)`. The first moments `m(δ)`
are sums over permutations `σ₁`, `σ₂` (`mvec`); the shapes with `i_{σ0} = i_{σ2}` are `(j, i, j) ∘ σ⁻¹`; the
colours give `cPair`; the slots are renumbered by `σ₁`, and `σ = σ₂⁻¹σ₁`.
-/

@[expose] public section

noncomputable section

open Finset
open scoped ContDiff

namespace YMFlow.M3.Proofs.Annulus

variable {N : ℕ}

/-! ## `lead` at the first moments -/

section Lead

variable {g : Sp3 → ℝ}

lemma lead_smul_left (x : Dir → ℝ) (a : ℝ) (u u' : Fin 3 → Dir → ℝ) : lead g x (a • u) u' = a * lead g x u u' := by
  rw [lead_eq1, map_smul, ← lead_eq1, smul_eq_mul]

lemma lead_smul_right (x : Dir → ℝ) (a : ℝ) (u u' : Fin 3 → Dir → ℝ) : lead g x u (a • u') = a * lead g x u u' := by
  rw [lead_eq2, map_smul, ← lead_eq2, smul_eq_mul]

lemma lead_zero_left (x : Dir → ℝ) (u' : Fin 3 → Dir → ℝ) : lead g x 0 u' = 0 := by rw [lead_eq1, map_zero]

lemma lead_zero_right (x : Dir → ℝ) (u : Fin 3 → Dir → ℝ) : lead g x u 0 = 0 := by rw [lead_eq2, map_zero]

/-- The leading term at the first moments, expanded over the permutations of the two moments. -/
lemma lead_mvec (x : Dir → ℝ) (δ : D3 × D3) :
    lead g x (mvec δ.1) (mvec δ.2) = ∑ σ₁ : Equiv.Perm (Fin 3), ∑ σ₂ : Equiv.Perm (Fin 3),
      ((Equiv.Perm.sign σ₁ : ℤ) : ℝ) * ((Equiv.Perm.sign σ₂ : ℤ) : ℝ) *
        (if dirs δ.1 (σ₁ 0) = dirs δ.1 (σ₁ 2) ∧ dirs δ.2 (σ₂ 0) = dirs δ.2 (σ₂ 2) then
          lead g x (Pi.single (σ₁ 0) (Pi.single (dirs δ.1 (σ₁ 1)) 1))
            (Pi.single (σ₂ 0) (Pi.single (dirs δ.2 (σ₂ 1)) 1)) else 0) := by
  unfold mvec
  rw [lead_sum_left]
  refine sum_congr rfl fun σ₁ _ => ?_
  rw [lead_smul_left, lead_sum_right, Finset.mul_sum]
  refine sum_congr rfl fun σ₂ _ => ?_
  rw [lead_smul_right]
  by_cases h1 : dirs δ.1 (σ₁ 0) = dirs δ.1 (σ₁ 2) <;> by_cases h2 : dirs δ.2 (σ₂ 0) = dirs δ.2 (σ₂ 2) <;>
    simp [h1, h2, lead_zero_left, lead_zero_right, mul_assoc]

end Lead

lemma norm_single_single (b : Fin 3) (a : Dir) : ‖(Pi.single b (Pi.single a (1 : ℝ)) : Fin 3 → Dir → ℝ)‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun c => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun d => ?_
  rcases eq_or_ne c b with rfl | hc
  · rcases eq_or_ne d a with rfl | hd
    · simp
    · simp [Pi.single_eq_of_ne hd]
  · simp [Pi.single_eq_of_ne hc]

lemma sum_comm5 {α β γ δ ε : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε]
    (F : α → β → γ → δ → ε → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, F a b c d e = ∑ c, ∑ d, ∑ e, ∑ a, ∑ b, F a b c d e := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, F a b c d e = ∑ a, ∑ c, ∑ b, ∑ d, ∑ e, F a b c d e :=
        sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ d, ∑ e, F a b c d e := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, ∑ e, F a b c d e :=
        sum_congr rfl fun c _ => sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, ∑ e, F a b c d e := sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ e, ∑ b, F a b c d e :=
        sum_congr rfl fun c _ => sum_congr rfl fun d _ => sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ e, ∑ a, ∑ b, F a b c d e :=
        sum_congr rfl fun c _ => sum_congr rfl fun d _ => Finset.sum_comm

/-- The slot values of a configuration: directions `d`, `d'` of the slots, the permutations `σ₁`, `σ₂` of the
first moments. -/
def Sl (X : Lie N) (Lf : ℝ → (Dir → ℝ) → Fin 3 → MatLine N) (R : ℝ) (x : Dir → ℝ) (d d' : Fin 3 → Dir)
    (σ₁ σ₂ : Equiv.Perm (Fin 3)) (t : ℝ) (c : Fin 3) : LieEnd N :=
  slotV X t (fun c => Lf R x c t (d c) (d' c)) (σ₁ 0) (σ₂ 0) (Pi.single (d (σ₁ 1)) 1) (Pi.single (d' (σ₂ 1)) 1) x c

/-- The slot values with the shapes `(j,i,j) ∘ σ₁⁻¹`, `(j',i',j') ∘ σ₂⁻¹`, slots renumbered by `σ₁`. -/
lemma Sl_eq (X : Lie N) (Lf : ℝ → (Dir → ℝ) → Fin 3 → MatLine N) (R : ℝ) (x : Dir → ℝ)
    (σ₁ σ₂ : Equiv.Perm (Fin 3)) (i j i' j' : Dir) (t : ℝ) (c : Fin 3) :
    Sl X Lf R x (fun c => (![j, i, j] : Fin 3 → Dir) (σ₁.symm c)) (fun c => (![j', i', j'] : Fin 3 → Dir) (σ₂.symm c))
      σ₁ σ₂ t (σ₁ c) = vgraphFactor X (Lf R x (σ₁ c)) c (σ₂⁻¹ * σ₁) i j i' j' t x := by
  have h := slotV_eq X t (Lf R x) σ₁ σ₂ i j i' j' x c
  unfold Sl
  simp only [Equiv.symm_apply_apply, Matrix.cons_val_one] at h ⊢
  exact h

variable (X : Lie N) (Lf : ℝ → (Dir → ℝ) → Fin 3 → MatLine N) (R : ℝ) (x : Dir → ℝ)

/-- The colour sum of one configuration is `cPair`. -/
lemma colour_cPair (hLF : M3.LineFrame.Stmt N)
    (hL : ∀ c i i' α β, ContDiff ℝ ∞ (fun z : ℝ × (Dir → ℝ) => Lf R x c z.1 i i' z.2 α β))
    (δ : D3 × D3) (σ₁ σ₂ : Equiv.Perm (Fin 3)) (c₀ : ℝ) :
    ∑ q : Fin 3 → LieIdx N, ∑ r : Fin 3 → LieIdx N, cComp (q 0) (q 1) (q 2) * cComp (r 0) (r 1) (r 2) *
      (c₀ * taylorCoeff 2 (fun t => ∏ c, Sl X Lf R x (dirs δ.1) (dirs δ.2) σ₁ σ₂ t c (q c) (r c))) =
      c₀ * taylorCoeff 2 (fun t => cPair (Sl X Lf R x (dirs δ.1) (dirs δ.2) σ₁ σ₂ t 0)
        (Sl X Lf R x (dirs δ.1) (dirs δ.2) σ₁ σ₂ t 1) (Sl X Lf R x (dirs δ.1) (dirs δ.2) σ₁ σ₂ t 2)) := by
  have hY : ∀ q r : Fin 3 → LieIdx N, ContDiff ℝ 2 (fun t => cComp (q 0) (q 1) (q 2) * cComp (r 0) (r 1) (r 2) *
      ∏ c, Sl X Lf R x (dirs δ.1) (dirs δ.2) σ₁ σ₂ t c (q c) (r c)) := fun q r =>
    contDiff_const.mul ((cd_slots X Lf R δ q r hLF (σ₁ 0) (σ₂ 0) _ _ x hL).of_le
      (WithTop.coe_le_coe.2 le_top))
  simp only [cPair_eq_sum]
  rw [YMFlow.Lib.Taylor.taylorCoeff_sum _ (fun q => ContDiff.sum fun r _ => hY q r) le_rfl, Finset.mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [YMFlow.Lib.Taylor.taylorCoeff_sum _ (fun r => hY q r) le_rfl, Finset.mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [YMFlow.Lib.Taylor.taylorCoeff_const_mul]
  ring

/-- `cPair` of the slot values of the shapes `(j,i,j) ∘ σ₁⁻¹`, `(j',i',j') ∘ σ₂⁻¹`. -/
lemma cPair_Sl (σ₁ σ₂ : Equiv.Perm (Fin 3)) (i j i' j' : Dir) (t : ℝ) :
    cPair (Sl X Lf R x (fun c => (![j, i, j] : Fin 3 → Dir) (σ₁.symm c))
        (fun c => (![j', i', j'] : Fin 3 → Dir) (σ₂.symm c)) σ₁ σ₂ t 0)
      (Sl X Lf R x (fun c => (![j, i, j] : Fin 3 → Dir) (σ₁.symm c))
        (fun c => (![j', i', j'] : Fin 3 → Dir) (σ₂.symm c)) σ₁ σ₂ t 1)
      (Sl X Lf R x (fun c => (![j, i, j] : Fin 3 → Dir) (σ₁.symm c))
        (fun c => (![j', i', j'] : Fin 3 → Dir) (σ₂.symm c)) σ₁ σ₂ t 2) =
    cPair (vgraphFactor X (Lf R x (σ₁ 0)) 0 (σ₂⁻¹ * σ₁) i j i' j' t x)
      (vgraphFactor X (Lf R x (σ₁ 1)) 1 (σ₂⁻¹ * σ₁) i j i' j' t x)
      (vgraphFactor X (Lf R x (σ₁ 2)) 2 (σ₂⁻¹ * σ₁) i j i' j' t x) := by
  rw [← cPair_perm (fun c => Sl X Lf R x (fun c => (![j, i, j] : Fin 3 → Dir) (σ₁.symm c))
    (fun c => (![j', i', j'] : Fin 3 → Dir) (σ₂.symm c)) σ₁ σ₂ t c) σ₁]
  simp only [Sl_eq]

lemma shape_sum_gen (σ₁ σ₂ : Equiv.Perm (Fin 3)) (f : (Fin 3 → Dir) → (Fin 3 → Dir) → ℝ) :
    ∑ δ : D3 × D3, (if dirs δ.1 (σ₁ 0) = dirs δ.1 (σ₁ 2) ∧ dirs δ.2 (σ₂ 0) = dirs δ.2 (σ₂ 2) then
      f (dirs δ.1) (dirs δ.2) else 0) =
      ∑ i, ∑ j, ∑ i', ∑ j', f (fun c => (![j, i, j] : Fin 3 → Dir) (σ₁.symm c))
        (fun c => (![j', i', j'] : Fin 3 → Dir) (σ₂.symm c)) := by
  rw [Fintype.sum_prod_type]
  have e1 : ∀ δ₁ : D3, (∑ δ₂ : D3, if dirs δ₁ (σ₁ 0) = dirs δ₁ (σ₁ 2) ∧ dirs δ₂ (σ₂ 0) = dirs δ₂ (σ₂ 2) then
      f (dirs δ₁) (dirs δ₂) else 0) = if dirs δ₁ (σ₁ 0) = dirs δ₁ (σ₁ 2) then
        (∑ δ₂ : D3, if dirs δ₂ (σ₂ 0) = dirs δ₂ (σ₂ 2) then f (dirs δ₁) (dirs δ₂) else 0) else 0 := fun δ₁ => by
    by_cases h : dirs δ₁ (σ₁ 0) = dirs δ₁ (σ₁ 2) <;> simp [h]
  rw [sum_congr rfl fun δ₁ _ => e1 δ₁,
    sum_D3_constr σ₁ (fun d => ∑ δ₂ : D3, if dirs δ₂ (σ₂ 0) = dirs δ₂ (σ₂ 2) then f d (dirs δ₂) else 0)]
  simp only [sum_D3_constr σ₂]

/-- The sum over the shapes with the constraints of the first moments. -/
lemma shape_sum (σ₁ σ₂ : Equiv.Perm (Fin 3)) (c₀ : ℝ) :
    ∑ δ : D3 × D3, (if dirs δ.1 (σ₁ 0) = dirs δ.1 (σ₁ 2) ∧ dirs δ.2 (σ₂ 0) = dirs δ.2 (σ₂ 2) then
      c₀ * taylorCoeff 2 (fun t => cPair (Sl X Lf R x (dirs δ.1) (dirs δ.2) σ₁ σ₂ t 0)
        (Sl X Lf R x (dirs δ.1) (dirs δ.2) σ₁ σ₂ t 1) (Sl X Lf R x (dirs δ.1) (dirs δ.2) σ₁ σ₂ t 2)) else 0) =
      c₀ * ∑ i, ∑ j, ∑ i', ∑ j', taylorCoeff 2 (fun t =>
        cPair (vgraphFactor X (Lf R x (σ₁ 0)) 0 (σ₂⁻¹ * σ₁) i j i' j' t x)
          (vgraphFactor X (Lf R x (σ₁ 1)) 1 (σ₂⁻¹ * σ₁) i j i' j' t x)
          (vgraphFactor X (Lf R x (σ₁ 2)) 2 (σ₂⁻¹ * σ₁) i j i' j' t x)) := by
  refine (shape_sum_gen σ₁ σ₂ (fun d d' => c₀ * taylorCoeff 2 (fun t =>
    cPair (Sl X Lf R x d d' σ₁ σ₂ t 0) (Sl X Lf R x d d' σ₁ σ₂ t 1) (Sl X Lf R x d d' σ₁ σ₂ t 2)))).trans ?_
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun i' _ => sum_congr rfl fun j' _ => ?_
  simp only [cPair_Sl]

lemma perm_reindex (Φ : Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) → ℝ) :
    ∑ σ₁ : Equiv.Perm (Fin 3), ∑ σ₂ : Equiv.Perm (Fin 3),
      ((Equiv.Perm.sign σ₁ : ℤ) : ℝ) * ((Equiv.Perm.sign σ₂ : ℤ) : ℝ) * Φ σ₁ (σ₂⁻¹ * σ₁) =
      ∑ σ₁ : Equiv.Perm (Fin 3), ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℝ) * Φ σ₁ σ := by
  refine sum_congr rfl fun σ₁ _ => ?_
  refine Fintype.sum_equiv ((Equiv.inv _).trans (Equiv.mulRight σ₁)) _ _ fun σ₂ => ?_
  simp only [Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_mulRight, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv]
  push_cast; ring_nf

/-- **The leading terms of a cubic graph are `𝔙_x`** (B:988-992), at one point `x`. -/
theorem lead_total (hLF : M3.LineFrame.Stmt N)
    (hL : ∀ c i i' α β, ContDiff ℝ ∞ (fun z : ℝ × (Dir → ℝ) => Lf R x c z.1 i i' z.2 α β))
    (g : (Fin 3 → LieIdx N) → (Fin 3 → LieIdx N) → D3 × D3 → Sp3 → ℝ) (hg : ∀ q r δ, ContDiff ℝ 3 (g q r δ))
    (c₀ : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hagree : ∀ q r δ (U U' : Fin 3 → Dir → ℝ), ‖U‖ < ε → ‖U'‖ < ε →
      g q r δ (x, U, U') = c₀ * gL X (Fd (FAof Lf) δ) q r R (x, U, U') 2) :
    ∑ q : Fin 3 → LieIdx N, ∑ r : Fin 3 → LieIdx N, ∑ δ : D3 × D3,
      cComp (q 0) (q 1) (q 2) * cComp (r 0) (r 1) (r 2) * lead (g q r δ) x (mvec δ.1) (mvec δ.2) =
      -2 * c₀ * ∑ τ : Equiv.Perm (Fin 3), Vgraph X x (fun b => Lf R x (τ b)) := by
  have nrm : ∀ (s : ℝ) (b : Fin 3) (a : Dir), |s| < ε →
      ‖s • (Pi.single b (Pi.single a (1 : ℝ)) : Fin 3 → Dir → ℝ)‖ < ε := fun s b a hs => by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg s) (norm_single_single b a)).trans_lt hs
  have hsingle : ∀ q r δ (σ₁ σ₂ : Equiv.Perm (Fin 3)),
      lead (g q r δ) x (Pi.single (σ₁ 0) (Pi.single (dirs δ.1 (σ₁ 1)) 1))
        (Pi.single (σ₂ 0) (Pi.single (dirs δ.2 (σ₂ 1)) 1)) =
      c₀ * taylorCoeff 2 (fun t => ∏ c, Sl X Lf R x (dirs δ.1) (dirs δ.2) σ₁ σ₂ t c (q c) (r c)) :=
    fun q r δ σ₁ σ₂ => lead_single X Lf R δ q r hLF (hg q r δ) (σ₁ 0) (σ₂ 0) _ _ x c₀ hε
      (fun s s' hs hs' => hagree q r δ _ _ (nrm s _ _ hs) (nrm s' _ _ hs')) hL
  simp only [lead_mvec, hsingle, Finset.mul_sum]
  rw [sum_comm5]
  have e1 : ∀ (δ : D3 × D3) (σ₁ σ₂ : Equiv.Perm (Fin 3)),
      ∑ q : Fin 3 → LieIdx N, ∑ r : Fin 3 → LieIdx N, cComp (q 0) (q 1) (q 2) * cComp (r 0) (r 1) (r 2) *
        (((Equiv.Perm.sign σ₁ : ℤ) : ℝ) * ((Equiv.Perm.sign σ₂ : ℤ) : ℝ) *
          (if dirs δ.1 (σ₁ 0) = dirs δ.1 (σ₁ 2) ∧ dirs δ.2 (σ₂ 0) = dirs δ.2 (σ₂ 2) then
            c₀ * taylorCoeff 2 (fun t => ∏ c, Sl X Lf R x (dirs δ.1) (dirs δ.2) σ₁ σ₂ t c (q c) (r c)) else 0)) =
      ((Equiv.Perm.sign σ₁ : ℤ) : ℝ) * ((Equiv.Perm.sign σ₂ : ℤ) : ℝ) *
        (if dirs δ.1 (σ₁ 0) = dirs δ.1 (σ₁ 2) ∧ dirs δ.2 (σ₂ 0) = dirs δ.2 (σ₂ 2) then
          c₀ * taylorCoeff 2 (fun t => cPair (Sl X Lf R x (dirs δ.1) (dirs δ.2) σ₁ σ₂ t 0)
            (Sl X Lf R x (dirs δ.1) (dirs δ.2) σ₁ σ₂ t 1) (Sl X Lf R x (dirs δ.1) (dirs δ.2) σ₁ σ₂ t 2))
          else 0) := fun δ σ₁ σ₂ => by
    rw [← colour_cPair X Lf R x hLF hL δ σ₁ σ₂ c₀]
    split_ifs
    · simp only [Finset.mul_sum]
      refine sum_congr rfl fun q _ => sum_congr rfl fun r _ => ?_
      ring_nf
    · simp
  simp only [e1]
  rw [Finset.sum_comm]
  simp only [Finset.sum_comm (γ := D3 × D3), ← Finset.mul_sum, shape_sum]
  rw [perm_reindex (fun σ₁ σ => c₀ * ∑ i, ∑ j, ∑ i', ∑ j', taylorCoeff 2 (fun t =>
    cPair (vgraphFactor X (Lf R x (σ₁ 0)) 0 σ i j i' j' t x) (vgraphFactor X (Lf R x (σ₁ 1)) 1 σ i j i' j' t x)
      (vgraphFactor X (Lf R x (σ₁ 2)) 2 σ i j i' j' t x)))]
  unfold Vgraph
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun τ _ => sum_congr rfl fun σ _ => ?_
  ring_nf

end YMFlow.M3.Proofs.Annulus
