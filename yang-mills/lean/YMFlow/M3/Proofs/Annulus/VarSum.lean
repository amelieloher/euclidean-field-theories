module

public import YMFlow.M3.Proofs.Annulus.Reindex

/-!
# l.annulus, helper: the varied cubic graphs as one graph (B:952)

For one placement `b` of the varied line, the cubic summands of `∂ℱ^{χ_R}[𝒢̇]`, `∂ℱ¹[χ_R𝒢̇]` and `∂ℱ¹[𝒢^χ]`
combine into one summand with the weight `1` and the line `V_x = (χ_R(x) - χ_R(m_e - m_f))𝒢̇ + 𝒢^χ`, `x` the
separation of the centres (`var_summand`, `var_tsum`).
-/

@[expose] public section

noncomputable section

open Finset

namespace YMFlow.M3.Proofs.Annulus

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- `coefProd` is linear in one factor. -/
lemma coefProd_lin3 {m : ℕ} (f g g' g'' : Fin m → Fin 3 → ℝ) (k : Fin m) (a a' : ℝ)
    (hk : ∀ j, f k j = a * g k j + a' * g' k j + g'' k j)
    (h : ∀ k', k' ≠ k → f k' = g k' ∧ g' k' = g k' ∧ g'' k' = g k') (n : ℕ) :
    coefProd f n = a * coefProd g n + a' * coefProd g' n + coefProd g'' n := by
  unfold coefProd
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  split_ifs
  · rw [← prod_mul_prod_compl {k}, ← prod_mul_prod_compl {k} (f := fun k' => g k' (c k')),
      ← prod_mul_prod_compl {k} (f := fun k' => g' k' (c k')), ← prod_mul_prod_compl {k} (f := fun k' => g'' k' (c k'))]
    have e1 : ∏ k' ∈ ({k} : Finset (Fin m))ᶜ, f k' (c k') = ∏ k' ∈ ({k} : Finset (Fin m))ᶜ, g k' (c k') :=
      prod_congr rfl fun k' hk' => by rw [(h k' (by simpa using hk')).1]
    have e2 : ∏ k' ∈ ({k} : Finset (Fin m))ᶜ, g' k' (c k') = ∏ k' ∈ ({k} : Finset (Fin m))ᶜ, g k' (c k') :=
      prod_congr rfl fun k' hk' => by rw [(h k' (by simpa using hk')).2.1]
    have e3 : ∏ k' ∈ ({k} : Finset (Fin m))ᶜ, g'' k' (c k') = ∏ k' ∈ ({k} : Finset (Fin m))ᶜ, g k' (c k') :=
      prod_congr rfl fun k' hk' => by rw [(h k' (by simpa using hk')).2.2]
    rw [e1, e2, e3, prod_singleton, prod_singleton, prod_singleton, prod_singleton, hk]
    ring
  · ring

/-- The line `V_x = (χ_R(x) - χ_R(m_e - m_f))𝒢̇ + 𝒢^χ` of the varied graphs (B:952). -/
def Vk (χ : ℝ → ℝ) (X : Lie N) (R : ℝ) (x : Dir → ℝ) : TKer N (Link ℤ) (Link ℤ) :=
  fun n e f => (chiR χ R x - chiR χ R (midpt e - midpt f)) • GdotKer X n e f + GchiKer χ X R n e f

lemma Vk_apply (χ : ℝ → ℝ) (X : Lie N) (R : ℝ) (x : Dir → ℝ) (n : Fin 3) (e f : Link ℤ) (α β : LieIdx N) :
    Vk χ X R x n e f α β =
      chiR χ R x * GdotKer X n e f α β - chiR χ R (midpt e - midpt f) * GdotKer X n e f α β +
        GchiKer χ X R n e f α β := by
  simp only [Vk, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma Vk_slot (χ : ℝ → ℝ) (X : Lie N) (R : ℝ) (x : Dir → ℝ) (n : Fin 3) (e f : Link ℤ) (α β : LieIdx N) :
    Vk χ X R x n e f α β =
      chiR χ R x * GdotKer X n e f α β + (-1) * (GdotKer X).cutoff linkSites linkSites (chiR χ R) n e f α β +
        GchiKer χ X R n e f α β := by
  rw [Vk_apply]
  show _ = _ + (-1) * (chiR χ R (midpt e - midpt f) * GdotKer X n e f α β) + _
  ring

/-- The lines of a graph with the line `A` at the place `b` and `B` elsewhere. -/
def lst {α : Type} (b : Fin 3) (A B : α) (c : Fin 3) : α := if c = b then A else B

lemma cubicSummand_lst (W : LocalTerms N c Cj) (X : Lie N) (ψ : (Dir → ℝ) → ℝ) (b : Fin 3)
    (A B : TKer N (Link ℤ) (Link ℤ)) (n : Fin 3) (p : (Dir × LieIdx N) × (Fin 5 → FLab N)) :
    (oneLatticePhi W X).cubicSummand ψ (lst b A B 0).labFF (lst b A B 1).labFF (lst b A B 2).labFF n p =
      xSummand W X ψ (fun _ => lst b A B) n p := by
  rw [cubicSummand_eq]
  congr 2
  funext _ k
  fin_cases k <;> rfl

/-- The entries of the line at the place `c` of a cubic summand. -/
def ent (L : (Dir → ℝ) → Fin 3 → TKer N (Link ℤ) (Link ℤ)) (p : (Dir × LieIdx N) × (Fin 5 → FLab N)) (c : Fin 3) :
    Fin 3 → ℝ :=
  fun m => L (sepX (cellF p.1) p.2) c m ((![cellF p.1, p.2 0, p.2 1] : Fin 3 → FLab N) c).1
    ((![p.2 2, p.2 3, p.2 4] : Fin 3 → FLab N) c).1 ((![cellF p.1, p.2 0, p.2 1] : Fin 3 → FLab N) c).2
    ((![p.2 2, p.2 3, p.2 4] : Fin 3 → FLab N) c).2

/-- The five factors of a cubic summand. -/
def slots (W : LocalTerms N c Cj) (X : Lie N) (L : (Dir → ℝ) → Fin 3 → TKer N (Link ℤ) (Link ℤ))
    (p : (Dir × LieIdx N) × (Fin 5 → FLab N)) : Fin 5 → Fin 3 → ℝ :=
  ![phiVert W X ![cellF p.1, p.2 0, p.2 1], phiVert W X ![p.2 2, p.2 3, p.2 4], ent L p 0, ent L p 1, ent L p 2]

lemma xSummand_slots (W : LocalTerms N c Cj) (X : Lie N) (ψ : (Dir → ℝ) → ℝ)
    (L : (Dir → ℝ) → Fin 3 → TKer N (Link ℤ) (Link ℤ)) (n : Fin 3) (p : (Dir × LieIdx N) × (Fin 5 → FLab N)) :
    xSummand W X ψ L n p = ψ (sepX (cellF p.1) p.2) * coefProd (slots W X L p) n := rfl

lemma slots_ent (W : LocalTerms N c Cj) (X : Lie N) (L : (Dir → ℝ) → Fin 3 → TKer N (Link ℤ) (Link ℤ))
    (p : (Dir × LieIdx N) × (Fin 5 → FLab N)) (b : Fin 3) :
    slots W X L p ⟨b + 2, by omega⟩ = ent L p b := by
  fin_cases b <;> rfl

/-- `xSummand` is linear in the line at the place `b`. -/
lemma xSummand_lin3 (W : LocalTerms N c Cj) (X : Lie N) (b : Fin 3) (ψ₁ : (Dir → ℝ) → ℝ)
    (L L1 L2 L3 : (Dir → ℝ) → Fin 3 → TKer N (Link ℤ) (Link ℤ))
    (ho : ∀ x c, c ≠ b → L x c = L1 x c ∧ L2 x c = L1 x c ∧ L3 x c = L1 x c)
    (hb : ∀ x m e f α β, L x b m e f α β =
      ψ₁ x * L1 x b m e f α β + (-1) * L2 x b m e f α β + L3 x b m e f α β)
    (n : Fin 3) (p : (Dir × LieIdx N) × (Fin 5 → FLab N)) :
    xSummand W X (fun _ => 1) L n p =
      xSummand W X ψ₁ L1 n p + (-1) * xSummand W X (fun _ => 1) L2 n p + xSummand W X (fun _ => 1) L3 n p := by
  simp only [xSummand_slots, one_mul]
  have hent : ∀ c, c ≠ b → ent L p c = ent L1 p c ∧ ent L2 p c = ent L1 p c ∧ ent L3 p c = ent L1 p c := by
    intro c hc
    obtain ⟨h1, h2, h3⟩ := ho (sepX (cellF p.1) p.2) c hc
    exact ⟨by unfold ent; rw [h1], by unfold ent; rw [h2], by unfold ent; rw [h3]⟩
  rw [coefProd_lin3 _ (slots W X L1 p) (slots W X L2 p) (slots W X L3 p) ⟨b + 2, by omega⟩ (ψ₁ (sepX (cellF p.1) p.2))
    (-1) (fun j => by rw [slots_ent, slots_ent, slots_ent, slots_ent]; exact hb _ _ _ _ _ _) ?_ n]
  · intro k hk
    fin_cases k
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · have := hent 0 (fun h => hk (by subst h; rfl))
      exact ⟨slots_ent W X L p 0 ▸ slots_ent W X L1 p 0 ▸ this.1, slots_ent W X L2 p 0 ▸ slots_ent W X L1 p 0 ▸ this.2.1,
        slots_ent W X L3 p 0 ▸ slots_ent W X L1 p 0 ▸ this.2.2⟩
    · have := hent 1 (fun h => hk (by subst h; rfl))
      exact ⟨slots_ent W X L p 1 ▸ slots_ent W X L1 p 1 ▸ this.1, slots_ent W X L2 p 1 ▸ slots_ent W X L1 p 1 ▸ this.2.1,
        slots_ent W X L3 p 1 ▸ slots_ent W X L1 p 1 ▸ this.2.2⟩
    · have := hent 2 (fun h => hk (by subst h; rfl))
      exact ⟨slots_ent W X L p 2 ▸ slots_ent W X L1 p 2 ▸ this.1, slots_ent W X L2 p 2 ▸ slots_ent W X L1 p 2 ▸ this.2.1,
        slots_ent W X L3 p 2 ▸ slots_ent W X L1 p 2 ▸ this.2.2⟩

lemma lst_self {α : Type} (b : Fin 3) (A B : α) : lst b A B b = A := if_pos rfl

lemma lst_ne {α : Type} {b c : Fin 3} (h : c ≠ b) (A B : α) : lst b A B c = B := if_neg h

/-- **The three varied summands at one placement are one summand** with the weight `1` and the line `V_x`. -/
lemma var_summand (W : LocalTerms N c Cj) (X : Lie N) (χ : ℝ → ℝ) (R : ℝ) (b : Fin 3)
    (G : TKer N (Link ℤ) (Link ℤ)) (n : Fin 3) (p : (Dir × LieIdx N) × (Fin 5 → FLab N)) :
    xSummand W X (fun _ => 1) (fun x => lst b (Vk χ X R x) G) n p =
      xSummand W X (chiR χ R) (fun _ => lst b (GdotKer X) G) n p -
        xSummand W X (fun _ => 1) (fun _ => lst b ((GdotKer X).cutoff linkSites linkSites (chiR χ R)) G) n p +
        xSummand W X (fun _ => 1) (fun _ => lst b (GchiKer χ X R) G) n p := by
  rw [xSummand_lin3 W X b (chiR χ R) (fun x => lst b (Vk χ X R x) G) (fun _ => lst b (GdotKer X) G)
    (fun _ => lst b ((GdotKer X).cutoff linkSites linkSites (chiR χ R)) G) (fun _ => lst b (GchiKer χ X R) G)
    (fun x c h => ⟨by simp only [lst_ne h], by simp only [lst_ne h], by simp only [lst_ne h]⟩)
    (fun x m e f α β => by simp only [lst_self]; exact Vk_slot χ X R x m e f α β) n p]
  ring

/-- **The varied graphs at one placement**, summed: the `tsum`s split for summable summands. -/
lemma var_tsum (W : LocalTerms N c Cj) (X : Lie N) (χ : ℝ → ℝ) (R : ℝ) (b : Fin 3)
    (G : TKer N (Link ℤ) (Link ℤ)) (n : Fin 3)
    (h2 : Summable fun p => |xSummand W X (chiR χ R) (fun _ => lst b (GdotKer X) G) n p|)
    (h3 : Summable fun p =>
      |xSummand W X (fun _ => 1) (fun _ => lst b ((GdotKer X).cutoff linkSites linkSites (chiR χ R)) G) n p|)
    (h4 : Summable fun p => |xSummand W X (fun _ => 1) (fun _ => lst b (GchiKer χ X R) G) n p|) :
    Summable (xSummand W X (fun _ => 1) (fun x => lst b (Vk χ X R x) G) n) ∧
    ∑' p, xSummand W X (fun _ => 1) (fun x => lst b (Vk χ X R x) G) n p =
      ∑' p, xSummand W X (chiR χ R) (fun _ => lst b (GdotKer X) G) n p -
        ∑' p, xSummand W X (fun _ => 1) (fun _ => lst b ((GdotKer X).cutoff linkSites linkSites (chiR χ R)) G) n p +
        ∑' p, xSummand W X (fun _ => 1) (fun _ => lst b (GchiKer χ X R) G) n p := by
  have e := funext (var_summand W X χ R b G n)
  rw [e]
  have s := (h2.of_abs.sub h3.of_abs).add h4.of_abs
  refine ⟨s, ?_⟩
  beta_reduce
  rw [Summable.tsum_add (h2.of_abs.sub h3.of_abs) h4.of_abs, Summable.tsum_sub h2.of_abs h3.of_abs]

end YMFlow.M3.Proofs.Annulus
