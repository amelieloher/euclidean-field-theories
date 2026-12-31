module

public import YMFlow.M2.Proofs.FormalTorus.PU.Heat

/-!
# x.formaltorus, helper: the push-forward commutes with the substitutions of the slots

A slot kernel `σ : X → Z → ℝ` with absolutely summable rows and `Σ_{v over v'} σ(u,v) = σ'(q u, v')`.
-/

@[expose] public section

noncomputable section

open Function

namespace YMFlow.M2.Proofs.FormalTorus.PU

open YMFlow YMFlow.M2

/-- A tuple as its first entry and its tail. -/
def consE (Z : Type) (d : ℕ) : Z × (Fin d → Z) ≃ (Fin (d + 1) → Z) := Fin.consEquiv fun _ => Z

theorem consE_prod {Z : Type} {d : ℕ} (f : Fin (d + 1) → Z → ℝ) (p : Z × (Fin d → Z)) :
    ∏ i, f i (consE Z d p i) = f 0 p.1 * ∏ i : Fin d, f i.succ (p.2 i) := by
  rw [Fin.prod_univ_succ]
  rfl

/-- A product of two summable functions, read through an equivalence. -/
theorem prod_equiv_tsum {Z S T : Type} (E : Z × S ≃ T) (g : Z → ℝ) (k : S → ℝ) (F : T → ℝ)
    (hF : ∀ p, F (E p) = g p.1 * k p.2) (hg : Summable g) (hk : Summable k) :
    Summable F ∧ ∑' t, F t = (∑' z, g z) * ∑' s, k s := by
  have hs : Summable fun p : Z × S => g p.1 * k p.2 := summable_mul_of_summable_norm hg.norm hk.norm
  have e : F ∘ E = fun p => g p.1 * k p.2 := funext hF
  refine ⟨E.summable_iff.1 (e ▸ hs), ?_⟩
  rw [← E.tsum_eq F, tsum_congr hF]
  exact (tsum_mul_tsum_of_summable_norm hg.norm hk.norm).symm

/-- The product kernel `v ↦ Π_i f_i(v_i)`, named so that the statements below have nothing to unfold. -/
def prK {Z : Type} {d : ℕ} (f : Fin d → Z → ℝ) (v : Fin d → Z) : ℝ := ∏ i, f i (v i)

theorem prK_consE {Z : Type} {d : ℕ} (f : Fin (d + 1) → Z → ℝ) (p : Z × (Fin d → Z)) :
    prK f (consE Z d p) = f 0 p.1 * prK (fun i => f i.succ) p.2 := consE_prod f p

theorem prK_step {Z : Type} {d : ℕ} (f : Fin (d + 1) → Z → ℝ) (hf : Summable (f 0))
    (h1 : Summable (prK fun i : Fin d => f i.succ)) :
    Summable (prK f) ∧ ∑' v, prK f v = (∑' z, f 0 z) * ∑' v, prK (fun i : Fin d => f i.succ) v :=
  prod_equiv_tsum (consE Z d) (f 0) (prK fun i : Fin d => f i.succ) (prK f) (prK_consE f) hf h1

theorem prK_tsum {Z : Type} (d : ℕ) (f : Fin d → Z → ℝ) (hf : ∀ i, Summable (f i)) :
    Summable (prK f) ∧ ∑' v, prK f v = ∏ i, ∑' z, f i z := by
  induction d with
  | zero =>
    have e : prK f = fun _ => 1 := funext fun v => by simp [prK]
    rw [e]
    exact ⟨(hasSum_unique _).summable, by simp⟩
  | succ d ih =>
    obtain ⟨h1, h2⟩ := ih (fun i => f i.succ) fun i => hf i.succ
    obtain ⟨h3, h4⟩ := prK_step f (hf 0) h1
    exact ⟨h3, by rw [h4, h2, Fin.prod_univ_succ]⟩

/-- The sum of a product over tuples is the product of the sums. -/
theorem pi_prod_tsum {Z : Type} (d : ℕ) (f : Fin d → Z → ℝ) (hf : ∀ i, Summable (f i)) :
    (Summable fun v : Fin d → Z => ∏ i, f i (v i)) ∧ ∑' v : Fin d → Z, ∏ i, f i (v i) = ∏ i, ∑' z, f i z :=
  prK_tsum d f hf

variable {N : ℕ} {X X' Z Z' A : Type}

/-- The push-forward for general slots. -/
def PG (qZ : Z → Z') {d : ℕ} (F : A → (Fin d → Z × LieIdx N) → ℝ) : (Fin d → Z' × LieIdx N) → ℝ := fun t =>
  ∑' p : A × (Fin d → Z × LieIdx N), pk ((fun i => (qZ (p.2 i).1, (p.2 i).2)) = t) (F p.1 p.2)

/-- The substitution by a slot kernel. -/
def sbs (σ : X → Z → ℝ) {d : ℕ} (F : (Fin d → X × LieIdx N) → ℝ) : (Fin d → Z × LieIdx N) → ℝ := fun s =>
  ∑' e : Fin d → X, (∏ i, σ (e i) (s i).1) * F (fun i => (e i, (s i).2))

/-- Pairs (links, colours) and tuples of slots. -/
def colE (d : ℕ) : (Fin d → X) × (Fin d → LieIdx N) ≃ (Fin d → X × LieIdx N) where
  toFun p := fun i => (p.1 i, p.2 i)
  invFun s := (fun i => (s i).1, fun i => (s i).2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem prod_bound {σ : X → Z → ℝ} {M : ℝ} (hσ : ∀ u, Summable (σ u)) (hM : ∀ u, ∑' v, |σ u v| ≤ M) {d : ℕ}
    (e : Fin d → X) : ∑' v : Fin d → Z, |∏ i, σ (e i) (v i)| ≤ M ^ d := by
  simp only [Finset.abs_prod]
  rw [(pi_prod_tsum d (fun i z => |σ (e i) z|) fun i => (hσ (e i)).abs).2]
  calc ∏ i, ∑' z, |σ (e i) z| ≤ ∏ _i : Fin d, M :=
        Finset.prod_le_prod (fun i _ => tsum_nonneg fun _ => abs_nonneg _) fun i _ => hM (e i)
    _ = M ^ d := by simp

/-- The double sum over the old links `e`, the new links `v`, the colours and the index converges absolutely. -/
theorem sbs_pair_summable {σ : X → Z → ℝ} {M : ℝ} (hσ : ∀ u, Summable (σ u)) (hM : ∀ u, ∑' v, |σ u v| ≤ M)
    {d : ℕ} {F : A → (Fin d → X × LieIdx N) → ℝ} (hF : Summable fun p : A × (Fin d → X × LieIdx N) => F p.1 p.2) :
    Summable fun p : (A × (Fin d → X × LieIdx N)) × (Fin d → Z) =>
      (∏ i, σ (p.1.2 i).1 (p.2 i)) * F p.1.1 p.1.2 := by
  rw [← summable_abs_iff]
  have h0 : 0 ≤ fun p : (A × (Fin d → X × LieIdx N)) × (Fin d → Z) =>
      |(∏ i, σ (p.1.2 i).1 (p.2 i)) * F p.1.1 p.1.2| := fun _ => abs_nonneg _
  rw [summable_prod_of_nonneg h0]
  have hs : ∀ r : A × (Fin d → X × LieIdx N), Summable fun v : Fin d → Z => |∏ i, σ (r.2 i).1 (v i)| :=
    fun r => (pi_prod_tsum d (fun i z => σ (r.2 i).1 z) fun i => hσ _).1.abs
  refine ⟨fun r => ?_, ?_⟩
  · simp only [abs_mul]
    exact (hs r).mul_right _
  · simp only [abs_mul]
    refine Summable.of_nonneg_of_le (fun r => tsum_nonneg fun _ => by positivity) (fun r => ?_)
      (hF.abs.mul_left (M ^ d))
    rw [tsum_mul_right]
    exact mul_le_mul_of_nonneg_right (prod_bound hσ hM fun i => (r.2 i).1) (abs_nonneg _)

/-- `((a, (e, α)), v) ↔ ((a, (v, α)), e)`. -/
def swE (d : ℕ) : (A × (Fin d → Z × LieIdx N)) × (Fin d → X) ≃ (A × (Fin d → X × LieIdx N)) × (Fin d → Z) where
  toFun p := ((p.1.1, fun i => (p.2 i, (p.1.2 i).2)), fun i => (p.1.2 i).1)
  invFun p := ((p.1.1, fun i => (p.2 i, (p.1.2 i).2)), fun i => (p.1.2 i).1)
  left_inv _ := rfl
  right_inv _ := rfl

theorem PG_sbs (qX : X → X') (qZ : Z → Z') [Fintype X'] {σ : X → Z → ℝ} {σ' : X' → Z' → ℝ} {M : ℝ}
    (hσ : ∀ u, Summable (σ u)) (hM : ∀ u, ∑' v, |σ u v| ≤ M)
    (hq : ∀ u v', ∑' v, pk (qZ v = v') (σ u v) = σ' (qX u) v') {d : ℕ} {F : A → (Fin d → X × LieIdx N) → ℝ}
    (hF : Summable fun p : A × (Fin d → X × LieIdx N) => F p.1 p.2) :
    (Summable fun p : A × (Fin d → Z × LieIdx N) => sbs σ (F p.1) p.2) ∧
      PG qZ (fun a => sbs σ (F a)) = sbs σ' (PG qX F) := by
  have hp := sbs_pair_summable hσ hM hF
  have hp' : Summable fun p : (A × (Fin d → Z × LieIdx N)) × (Fin d → X) =>
      (∏ i, σ (p.2 i) (p.1.2 i).1) * F p.1.1 (fun i => (p.2 i, (p.1.2 i).2)) := (swE d).summable_iff.2 hp
  refine ⟨hp'.prod, funext fun t => ?_⟩
  have hL : PG qZ (fun a => sbs σ (F a)) t = ∑' r : A × (Fin d → X × LieIdx N),
      ∑' v : Fin d → Z, pk ((fun i => (qZ (v i), (r.2 i).2)) = t) ((∏ i, σ (r.2 i).1 (v i)) * F r.1 r.2) := by
    have h1 := summable_pk hp' fun p => (fun i => (qZ (p.1.2 i).1, (p.1.2 i).2)) = t
    have h2 := summable_pk hp fun p => (fun i => (qZ (p.2 i), (p.1.2 i).2)) = t
    unfold PG sbs
    simp only [pk_tsum]
    exact (Summable.tsum_prod h1).symm.trans (((swE d).tsum_eq (fun p : (A × (Fin d → X × LieIdx N)) × (Fin d → Z) =>
      pk ((fun i => (qZ (p.2 i), (p.1.2 i).2)) = t) ((∏ i, σ (p.1.2 i).1 (p.2 i)) * F p.1.1 p.1.2))).trans
        (Summable.tsum_prod h2))
  have hI : ∀ r : A × (Fin d → X × LieIdx N),
      ∑' v : Fin d → Z, pk ((fun i => (qZ (v i), (r.2 i).2)) = t) ((∏ i, σ (r.2 i).1 (v i)) * F r.1 r.2) =
        pk ((fun i => (r.2 i).2) = fun i => (t i).2) (∏ i, σ' (qX (r.2 i).1) (t i).1) * F r.1 r.2 := by
    intro r
    have e : ∀ v : Fin d → Z, pk ((fun i => (qZ (v i), (r.2 i).2)) = t) ((∏ i, σ (r.2 i).1 (v i)) * F r.1 r.2) =
        pk ((fun i => (r.2 i).2) = fun i => (t i).2) (∏ i, pk (qZ (v i) = (t i).1) (σ (r.2 i).1 (v i))) *
          F r.1 r.2 := by
      intro v
      by_cases hc : (fun i => (r.2 i).2) = fun i => (t i).2
      · rw [pk_pos hc]
        by_cases hv : ∀ i, qZ (v i) = (t i).1
        · rw [pk_pos (funext fun i => Prod.ext (hv i) (congrFun hc i))]
          congr 1
          exact Finset.prod_congr rfl fun i _ => (pk_pos (hv i) _).symm
        · rw [pk_neg fun h => hv fun i => congrArg Prod.fst (congrFun h i)]
          push Not at hv
          obtain ⟨i, hi⟩ := hv
          rw [Finset.prod_eq_zero (Finset.mem_univ i) (pk_neg hi _), zero_mul]
      · rw [pk_neg hc, pk_neg fun h => hc (funext fun i => congrArg Prod.snd (congrFun h i)), zero_mul]
    rw [tsum_congr e, tsum_mul_right, ← pk_tsum,
      (pi_prod_tsum d (fun i z => pk (qZ z = (t i).1) (σ (r.2 i).1 z)) fun i => summable_pk (hσ _) _).2]
    simp only [hq]
  rw [hL, tsum_congr hI]
  have hg := psh_pair (fun r : A × (Fin d → X × LieIdx N) => fun i => ((qX (r.2 i).1, (r.2 i).2) : X' × LieIdx N))
    hF (fun t' => pk ((fun i => (t' i).2) = fun i => (t i).2) (∏ i, σ' (t' i).1 (t i).1))
  refine hg.symm.trans ?_
  unfold sbs
  rw [tsum_fintype, ← (colE d).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_eq_single fun i => (t i).2]
  · simp only [colE, Equiv.coe_fn_mk]
    rw [pk_pos trivial]
    rfl
  · intro α _ hα
    simp only [colE, Equiv.coe_fn_mk]
    rw [pk_neg hα, zero_mul]
  · simp

end YMFlow.M2.Proofs.FormalTorus.PU
