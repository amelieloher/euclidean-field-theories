module

public import YMFlow.M2.Proofs.FormalTorus.FZ.Lin2

/-!
# x.formaltorus, helper: the push-forward of kernels along a projection of the slots (`Sym`, trace, `𝓛`)

`PA F t = Σ' (a, s), q s = t, F a s` for a family `F` of kernels with an index set `A`.
-/

@[expose] public section

noncomputable section

open Function

namespace YMFlow.M2.Proofs.FormalTorus.PU

open YMFlow YMFlow.M2

variable {N : ℕ} {Fi Co Fi' Co' A : Type}

/-- The projection of a slot. -/
def qm (qF : Fi → Fi') (qC : Co → Co') (p : MSlot Fi Co N) : MSlot Fi' Co' N := (Sum.map qF qC p.1, p.2)

/-- The projection of a tuple of slots. -/
def qt (qF : Fi → Fi') (qC : Co → Co') {d : ℕ} (s : Fin d → MSlot Fi Co N) : Fin d → MSlot Fi' Co' N :=
  fun i => qm qF qC (s i)

open Classical in
/-- `x` if `P` holds and `0` otherwise (with the classical decidability, so that no instance enters the statements). -/
def pk (P : Prop) (x : ℝ) : ℝ := if P then x else 0

theorem pk_pos {P : Prop} (h : P) (x : ℝ) : pk P x = x := if_pos h

theorem pk_neg {P : Prop} (h : ¬ P) (x : ℝ) : pk P x = 0 := if_neg h

theorem pk_zero (P : Prop) : pk P 0 = 0 := by unfold pk; split_ifs <;> rfl

theorem pk_mul (P : Prop) (c x : ℝ) : pk P (c * x) = c * pk P x := by unfold pk; split_ifs <;> simp

theorem pk_and (P Q : Prop) (x : ℝ) : pk (P ∧ Q) x = pk P (pk Q x) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [pk, hP, hQ]

theorem pk_sum {ι : Type} (P : Prop) (I : Finset ι) (f : ι → ℝ) : pk P (∑ i ∈ I, f i) = ∑ i ∈ I, pk P (f i) := by
  by_cases hP : P <;> simp [pk, hP]

theorem pk_tsum {ι : Type} (P : Prop) (f : ι → ℝ) : pk P (∑' i, f i) = ∑' i, pk P (f i) := by
  by_cases hP : P <;> simp [pk, hP]

theorem abs_pk_le (P : Prop) (x : ℝ) : |pk P x| ≤ |x| := by
  by_cases hP : P <;> simp [pk, hP]

/-- The push-forward `t ↦ Σ_{a, s : q s = t} F a s`. -/
def PA (qF : Fi → Fi') (qC : Co → Co') {d : ℕ} (F : A → MKern Fi Co N d) : MKern Fi' Co' N d := fun t =>
  ∑' p : A × (Fin d → MSlot Fi Co N), pk (qt qF qC p.2 = t) (F p.1 p.2)

/-- The family is summable over the index and the slots. -/
def SA {d : ℕ} (F : A → MKern Fi Co N d) : Prop := Summable fun p : A × (Fin d → MSlot Fi Co N) => F p.1 p.2

theorem summable_pk {S : Type} {F : S → ℝ} (hF : Summable F) (P : S → Prop) : Summable fun s => pk (P s) (F s) :=
  Summable.of_norm_bounded hF.abs fun s => by rw [Real.norm_eq_abs]; exact abs_pk_le _ _

/-- A finite sum against a push-forward. -/
theorem psh_pair {S T : Type} [Fintype T] (q : S → T) {F : S → ℝ} (hF : Summable F) (g : T → ℝ) :
    ∑ t, g t * ∑' s, pk (q s = t) (F s) = ∑' s, g (q s) * F s := by
  simp only [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun t _ => (summable_pk hF fun s => q s = t).mul_left (g t)]
  refine tsum_congr fun s => ?_
  rw [Finset.sum_eq_single (q s)]
  · rw [pk_pos rfl]
  · intro t _ ht; rw [pk_neg (Ne.symm ht), mul_zero]
  · simp

/-- A function on a finite type composed with a map is bounded: products with summable families are summable. -/
theorem summable_bdd_mul {S T : Type} [Finite T] (q : S → T) {F : S → ℝ} (hF : Summable F) (g : T → ℝ) :
    Summable fun s => g (q s) * F s := by
  obtain ⟨M, hM⟩ := (Set.finite_range fun t => |g t|).bddAbove
  refine Summable.of_norm_bounded (hF.abs.mul_left M) fun s => ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hM ⟨q s, rfl⟩) (abs_nonneg _)

/-- The fibre of an injective parametrisation. -/
theorem psh_fibre {S T R U W W' : Type} (q : S → T) (r : R → U) (π : W → W') (ι : W → R → S)
    (ι' : W' → U → T) (hι : Injective fun p : W × R => ι p.1 p.2) (hι' : Injective fun p : W' × U => ι' p.1 p.2)
    (h1 : ∀ w ρ, q (ι w ρ) = ι' (π w) (r ρ)) (h2 : ∀ s w' u, q s = ι' w' u → ∃ w ρ, s = ι w ρ)
    (F : S → ℝ) (w' : W') (u : U) :
    ∑' s, pk (q s = ι' w' u) (F s) = ∑' p : W × R, pk (π p.1 = w') (pk (r p.2 = u) (F (ι p.1 p.2))) := by
  rw [← hι.tsum_eq (f := fun s => pk (q s = ι' w' u) (F s))]
  · refine tsum_congr fun p => ?_
    have e : (q (ι p.1 p.2) = ι' w' u) = (π p.1 = w' ∧ r p.2 = u) := by
      rw [h1]
      refine propext ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
      simpa using hι' (a₁ := (π p.1, r p.2)) (a₂ := (w', u)) h
    rw [← pk_and, ← e]
  · intro s hs
    by_cases h : q s = ι' w' u
    · obtain ⟨w, ρ, rfl⟩ := h2 s w' u h
      exact ⟨(w, ρ), rfl⟩
    · exact absurd (pk_neg h _) hs

/-- The push-forward along injections: `Σ_{w'} c(w') (q_*F)(ι' w' u) = r_*(ρ ↦ Σ'_w c(π w) F(ι w ρ))(u)`. -/
theorem psh_inj {S T R U W W' : Type} [Fintype W'] (q : S → T) (r : R → U) (π : W → W') (ι : W → R → S)
    (ι' : W' → U → T) (hι : Injective fun p : W × R => ι p.1 p.2) (hι' : Injective fun p : W' × U => ι' p.1 p.2)
    (h1 : ∀ w ρ, q (ι w ρ) = ι' (π w) (r ρ)) (h2 : ∀ s w' u, q s = ι' w' u → ∃ w ρ, s = ι w ρ)
    {F : S → ℝ} (hF : Summable F) (c : W' → ℝ) (u : U) :
    ∑ w', c w' * ∑' s, pk (q s = ι' w' u) (F s) = ∑' ρ, pk (r ρ = u) (∑' w, c (π w) * F (ι w ρ)) := by
  have hP : Summable fun p : W × R => c (π p.1) * F (ι p.1 p.2) :=
    summable_bdd_mul (fun p : W × R => π p.1) (hF.comp_injective hι) c
  have hPu := summable_pk hP fun p => r p.2 = u
  simp only [psh_fibre q r π ι ι' hι hι' h1 h2 F]
  have hFι : Summable fun p : W × R => F (ι p.1 p.2) := hF.comp_injective hι
  rw [psh_pair (fun p : W × R => π p.1) (summable_pk hFι fun p => r p.2 = u) c]
  simp only [← pk_mul]
  have h3 := (Equiv.prodComm R W).tsum_eq (fun p : W × R => pk (r p.2 = u) (c (π p.1) * F (ι p.1 p.2)))
  have h4 : Summable fun p : R × W => pk (r p.1 = u) (c (π p.2) * F (ι p.2 p.1)) :=
    (Equiv.prodComm R W).summable_iff.2 hPu
  rw [← h3]
  refine (Summable.tsum_prod h4).trans (tsum_congr fun ρ =>
    (pk_tsum (r ρ = u) fun w => c (π w) * F (ι w ρ)).symm)

variable (qF : Fi → Fi') (qC : Co → Co')

/-! ## Sym -/

/-- The permutation of the slots, with the index fixed. -/
def permE {d : ℕ} (σ : Equiv.Perm (Fin d)) : A × (Fin d → MSlot Fi Co N) ≃ A × (Fin d → MSlot Fi Co N) where
  toFun p := (p.1, p.2 ∘ σ)
  invFun p := (p.1, p.2 ∘ σ.symm)
  left_inv p := Prod.ext rfl (funext fun i => by simp)
  right_inv p := Prod.ext rfl (funext fun i => by simp)

theorem SA_perm {d : ℕ} {F : A → MKern Fi Co N d} (hF : SA F) (σ : Equiv.Perm (Fin d)) :
    Summable fun p : A × (Fin d → MSlot Fi Co N) => F p.1 (p.2 ∘ σ) :=
  (permE σ).summable_iff.2 hF

theorem SA_sym {d : ℕ} {F : A → MKern Fi Co N d} (hF : SA F) : SA fun a => (F a).sym :=
  Summable.mul_left _ (summable_sum fun σ _ => SA_perm hF σ)

theorem PA_perm {d : ℕ} (F : A → MKern Fi Co N d) (σ : Equiv.Perm (Fin d)) (t : Fin d → MSlot Fi' Co' N) :
    ∑' p : A × (Fin d → MSlot Fi Co N), pk (qt qF qC p.2 = t) (F p.1 (p.2 ∘ σ)) = PA qF qC F (t ∘ σ) := by
  unfold PA
  rw [← (permE σ).tsum_eq (fun p : A × (Fin d → MSlot Fi Co N) => pk (qt qF qC p.2 = t ∘ σ) (F p.1 p.2))]
  refine tsum_congr fun p => ?_
  have e : (qt qF qC (permE σ p).2 = t ∘ σ) = (qt qF qC p.2 = t) := by
    refine propext ⟨fun h => ?_, ?_⟩
    · funext i
      have h' := congrFun h (σ.symm i)
      simpa [qt, permE] using h'
    · rintro rfl
      rfl
  rw [e]
  rfl

theorem PA_sym {d : ℕ} {F : A → MKern Fi Co N d} (hF : SA F) :
    PA qF qC (fun a => (F a).sym) = (PA qF qC F).sym := by
  funext t
  have e : PA qF qC (fun a => (F a).sym) t = ∑' p : A × (Fin d → MSlot Fi Co N), (d.factorial : ℝ)⁻¹ *
      ∑ σ : Equiv.Perm (Fin d), pk (qt qF qC p.2 = t) (F p.1 (p.2 ∘ σ)) :=
    tsum_congr fun p => by unfold MKern.sym; rw [pk_mul, pk_sum]
  rw [e, tsum_mul_left, Summable.tsum_finsetSum fun σ _ => summable_pk (SA_perm hF σ) _]
  exact congrArg _ (Finset.sum_congr rfl fun σ _ => PA_perm qF qC F σ t)

end YMFlow.M2.Proofs.FormalTorus.PU
