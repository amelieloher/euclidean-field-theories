module

public import YMFlow.M3.Proofs.Generator.Rep

/-!
# l.generator, helper: kernels of which the coefficients below an order vanish
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace YMFlow.M3.Proofs.Generator

open YMFlow YMFlow.Lib.Ward YMFlow.M3 YMFlow.Lib.Taylor

variable {N : ℕ} {S S' S'' : Type}

/-- The coefficients of the orders `< n` vanish. -/
def Van (n : ℕ) (F : TKer N S S') : Prop := ∀ k : Fin 3, (k : ℕ) < n → F k = 0

theorem Van.zero {F : TKer N S S'} (h : Van 3 F) : F = 0 := funext fun k => h k k.2

theorem van_zero (F : TKer N S S') : Van 0 F := fun _ h => absurd h (Nat.not_lt_zero _)

theorem Van.sub {n : ℕ} {F G : TKer N S S'} (h : Van n F) (h' : Van n G) : Van n (F - G) := fun k hk => by
  rw [show (F - G) k = F k - G k from rfl, h k hk, h' k hk, sub_zero]

theorem Van.adj {n : ℕ} {F : TKer N S S'} (h : Van n F) : Van n F.adj := fun k hk => by
  funext s' s
  show (F k s s').transpose = 0
  rw [h k hk]; exact Matrix.transpose_zero

theorem Van.succ {n : Fin 3} {F : TKer N S S'} (h : Van n F) (h0 : F n = 0) : Van (n + 1) F := fun k hk => by
  rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h1 | h1
  · exact h k h1
  · rw [Fin.ext h1]; exact h0

/-- A product with a first factor of which the orders `< n` vanish. -/
theorem Van.mul_l {n : Fin 3} {F : TKer N S S'} (h : Van n F) (G : TKer N S' S'') :
    Van n (F.mul G) ∧ F.mul G n = Lib.Resolvent.pp (F n) (G 0) := by
  have h0 : ∀ a : Fin 3, (a : ℕ) < n → ∀ (b : Fin 3) s s'', ∑' s', F a s s' * G b s' s'' = 0 := fun a ha b s s'' => by
    rw [h a ha]; exact (tsum_congr fun s' => zero_mul _).trans tsum_zero
  refine ⟨fun k hk => ?_, ?_⟩
  · funext s s''
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    split_ifs with hab
    · exact h0 a (by omega) b s s''
    · rfl
  · funext s s''
    refine (Finset.sum_eq_single n (fun a _ ha => Finset.sum_eq_zero fun b _ => ?_) fun h => absurd (Finset.mem_univ _) h).trans
      ((Finset.sum_eq_single 0 (fun b _ hb => ?_) fun h => absurd (Finset.mem_univ _) h).trans ?_)
    · split_ifs with hab
      · exact h0 a (lt_of_le_of_ne (by omega) fun e => ha (Fin.ext e)) b s s''
      · rfl
    · rw [if_neg]; intro hab; exact hb (Fin.ext (by simpa using hab))
    · rw [if_pos (by simp)]; rfl

/-- A product with a second factor of which the orders `< n` vanish. -/
theorem Van.mul_r {n : Fin 3} {G : TKer N S' S''} (h : Van n G) (F : TKer N S S') :
    Van n (F.mul G) ∧ F.mul G n = Lib.Resolvent.pp (F 0) (G n) := by
  have h0 : ∀ a : Fin 3, (a : ℕ) < n → ∀ (b : Fin 3) s s'', ∑' s', F b s s' * G a s' s'' = 0 := fun a ha b s s'' => by
    rw [h a ha]; exact (tsum_congr fun s' => mul_zero _).trans tsum_zero
  refine ⟨fun k hk => ?_, ?_⟩
  · funext s s''
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    split_ifs with hab
    · exact h0 b (by omega) a s s''
    · rfl
  · funext s s''
    refine (Finset.sum_eq_single 0 (fun a _ ha => Finset.sum_eq_zero fun b _ => ?_) fun h => absurd (Finset.mem_univ _) h).trans
      ((Finset.sum_eq_single n (fun b _ hb => ?_) fun h => absurd (Finset.mem_univ _) h).trans ?_)
    · have ha' : (a : ℕ) ≠ 0 := fun e => ha (Fin.ext e)
      split_ifs with hab
      · exact h0 b (by omega) a s s''
      · rfl
    · rw [if_neg]; intro hab; exact hb (Fin.ext (by simpa using hab))
    · rw [if_pos (by simp)]; rfl

theorem tcM_Ups_zero (X : Lie N) (x y : Dir → ℝ) : tcM_Scaling 0 (fun t => Upsilon X t x y) = 1 := by
  rw [tcM_zero, YMFlow.Lib.Misc.Upsilon_zero]

/-- The lowest coefficient of a product with a transport. -/
theorem Van.ups {n : Fin 3} {F : TKer N S S'} (h : Van n F) (X : Lie N) (x y : Dir → ℝ) (s : S) (s' : S') (k : Fin 3)
    (hk : (k : ℕ) ≤ n) : tcM_Scaling k (fun t => Upsilon X t x y * F.eval t s s') = F k s s' := by
  rw [tcM_mul_Scaling (smM_Upsilon X x y) (smM_eval F s s') (by omega), Finset.sum_eq_single 0]
  · rw [tcM_Ups_zero, one_mul]; exact tcM_eval_Scaling F s s' k
  · intro i hi h0
    have h1 := Finset.mem_range.1 hi
    have h2 : tcM_Scaling (k - i) (fun t => F.eval t s s') = F ⟨k - i, by omega⟩ s s' :=
      tcM_eval_Scaling F s s' ⟨k - i, by omega⟩
    rw [h2, h ⟨k - i, by omega⟩ (by show (k : ℕ) - i < n; omega)]
    exact mul_zero _
  · exact fun h0 => absurd (Finset.mem_range.2 (Nat.succ_pos _)) h0

/-- The lowest coefficient in transport frames. -/
theorem Van.frm {n : Fin 3} {F : TKer N S S'} (h : Van n F) (X : Lie N) (dS : SiteData S) (dS' : SiteData S') (s : S) (s' : S') :
    fc X dS dS' F n s s' = F n s s' := h.ups X _ _ s s' n le_rfl

/-- The kernel with the single order `n`. -/
def zn (n : Fin 3) (f : S → S' → LieEnd N) : TKer N S S' := fun k s s' => if k = n then f s s' else 0

theorem van_zn (n : Fin 3) (f : S → S' → LieEnd N) : Van n (zn n f) := fun k hk => by
  funext s s'; exact if_neg fun h => by rw [h] at hk; exact lt_irrefl _ hk

/-- The kernel of the order `n` in transport frames. -/
theorem van_oF (X : Lie N) (dS : SiteData S) (dS' : SiteData S') (n : Fin 3) (f : S → S' → LieEnd N) :
    Van n (oF X dS dS' (zn n f)) ∧ oF X dS dS' (zn n f) n = f := by
  have h1 : ∀ k : Fin 3, (k : ℕ) ≤ n → ∀ s s', oF X dS dS' (zn n f) k s s' = zn n f k s s' := fun k hk s s' =>
    (van_zn n f).ups X (dS.pos s) (dS'.pos s') s s' k hk
  refine ⟨fun k hk => ?_, ?_⟩
  · funext s s'; rw [h1 k hk.le, van_zn n f k hk]
  · funext s s'; rw [h1 n le_rfl]; exact if_pos rfl

section Coarse

variable {X : Lie N} {b : ℕ} {a : ℤ}

/-- The lowest coefficient of a family given by symbols, on the links of the coarse lattice. -/
theorem Rep.coefL {F : ℝ → TKer N (Link ℤ) (Link ℤ)} (h : Rep X b .coarseL .coarseL a F) (n : Fin 3)
    (hv : ∀ R : ℝ, 2 ≤ R → Van n (F R)) : ∃ (c : ℕ) (f : Rg → Fam N Dir Dir), SymF lr ((a : ℝ) - 4 + 2 * (n : ℕ)) c f ∧
      ∀ R : Rg, F R.1 n = kk lkL lkL (f R) := by
  obtain ⟨c, φ, h1, h2⟩ := h.rep
  refine ⟨c, fun R τ τ' => φ n R (false, 0, some τ) (false, 0, some τ'), (h1 n).comp fun p : Rg × Dir × Dir × LieIdx N × LieIdx N =>
    (p.1, (false, 0, some p.2.1), (false, 0, some p.2.2.1), p.2.2.2), fun R => ?_⟩
  funext e e' α β
  rw [← (hv R.1 R.2).frm X (JSpace.coarseL.sites b) (JSpace.coarseL.sites b)]
  exact h2 n R e e' α β

/-- The lowest coefficient of a family given by symbols, from the links to the points of the coarse lattice. -/
theorem Rep.coefP {F : ℝ → TKer N (Pt ℤ) (Link ℤ)} (h : Rep X b .coarseP .coarseL a F) (n : Fin 3)
    (hv : ∀ R : ℝ, 2 ≤ R → Van n (F R)) : ∃ (c : ℕ) (f : Rg → Fam N Unit Dir), SymF lr ((a : ℝ) - 4 + 2 * (n : ℕ)) c f ∧
      ∀ R : Rg, F R.1 n = kk lkP lkL (f R) := by
  obtain ⟨c, φ, h1, h2⟩ := h.rep
  refine ⟨c, fun R _ τ' => φ n R (false, 0, none) (false, 0, some τ'), (h1 n).comp fun p : Rg × Unit × Dir × LieIdx N × LieIdx N =>
    (p.1, (false, 0, none), (false, 0, some p.2.2.1), p.2.2.2), fun R => ?_⟩
  funext x e' α β
  rw [← (hv R.1 R.2).frm X (JSpace.coarseP.sites b) (JSpace.coarseL.sites b)]
  refine (h2 n R x e' α β).trans ?_
  show _ = φ n R _ _ α β (lkP.pos x - lkL.pos e')
  rw [pos_P]; rfl

end Coarse

end YMFlow.M3.Proofs.Generator
