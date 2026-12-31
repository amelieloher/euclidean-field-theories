module

public import SigmaModel.Statements.Moves.Increment
public import SigmaModel.Proofs.Moves.LocalIncrement.Agree

/-!
# `CompactLocalIncrement.Stmt` (u.cpt.local-drop-test, P2:L1726–1729, L1769)

The changed set is written as a pattern on a base point. The fields are retracted onto the box of
the pattern, widened by `s + 1`, and only the changed set is moved. On the reference the increment
is the average over the eight orientations about the centre. On a grid it is the reference one when
both axes of the changed set are far from the cuts, and otherwise the average on the grid over the
orientations of the free axes. The range is `4 (s + l + 1)`.
-/

@[expose] public section

open SigmaModel.Compact

namespace SigmaModel

namespace CompactLocalIncrement

/-! ### The local properties of an average of retracted increments -/

theorem average_bound {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (d B : ℝ)
    (h : ∀ i, |f i - d| ≤ B) : |(∑ i, f i) / (Fintype.card ι : ℝ) - d| ≤ B := by
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have e : (∑ i, f i) / (Fintype.card ι : ℝ) - d = (∑ i, (f i - d)) / (Fintype.card ι : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sub_div,
      mul_div_cancel_left₀ d hc.ne']
  rw [e, abs_div, abs_of_pos hc, div_le_iff₀ hc]
  calc |∑ i, (f i - d)| ≤ ∑ i, |f i - d| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, B := Finset.sum_le_sum fun i _ => h i
    _ = B * Fintype.card ι := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- The four clauses of `LocalIncrement` at a set with a pattern. -/
theorem local_average {R T n s l : ℕ} [NeZero R] [NeZero T] {ι : Type*} [Fintype ι]
    [Nonempty ι] {τ C c agr : ℝ} (hτ : 0 < τ) {U : Config (Site R R) n → ℝ}
    {W : Config (Site T T) n → ℝ} (hW : IsRegularEnergy τ C c W) (hR : Big s l R) (P : Pat l)
    (lo : Site R R) (g : ι → Site T T → ℤ × ℤ) (win : ι → Site T T → Prop)
    (hg : ∀ k, Reads P (s + 1) (g k) (win k))
    (F : Config (Site R R) n → Config (Site R R) n → ℝ)
    (hF : ∀ q q', F q q' = (∑ k, term W (P.A.image (emb lo)) (fun t => emb lo (g k t)) (win k)
      q q') / (Fintype.card ι : ℝ))
    (happ : ∀ k, ∀ q ∈ chart τ, ∀ q' ∈ chart τ, (∀ x ∉ P.A.image (emb lo), q x = q' x) →
      |term W (P.A.image (emb lo)) (fun t => emb lo (g k t)) (win k) q q' - (U q' - U q)| ≤
        C * P.A.card * Real.exp (-agr * s)) :
    let A := P.A.image (emb lo)
    let r := 4 * (s + l + 1)
    (∀ z ∈ IncrementPairs (n := n) τ A r, ∀ z' ∈ IncrementPairs (n := n) τ A r,
      (∀ x ∈ neighbourhood A r, z.1 x = z'.1 x ∧ z.2 x = z'.2 x) →
      F z.1 z.2 = F z'.1 z'.2) ∧
    (∀ z ∈ IncrementPairs (n := n) τ A r, ∀ a : Amb n ≃ₗᵢ[ℝ] Amb n,
      F (rotConfig a z.1) (rotConfig a z.2) = F z.1 z.2) ∧
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (normalizedExtension fun w => F (replaceOn (n := n) A w).1 (replaceOn A w).2)
      (ambientChart {w | replaceOn A w ∈ IncrementPairs τ A r}) ∧
    ∀ q ∈ chart τ, ∀ q' ∈ chart τ, (∀ x ∉ A, q x = q' x) →
      |F q q' - (U q' - U q)| ≤ C * A.card * Real.exp (-agr * s) := by
  classical
  intro A r
  have mem : ∀ k t, emb lo (g k t) ∈ neighbourhood A r := fun k t =>
    emb_mem_neighbourhood hR P lo ((hg k).box t)
  have charts : ∀ z ∈ IncrementPairs (n := n) τ A r, ∀ k,
      (fun t => z.1 (emb lo (g k t))) ∈ chart τ ∧
        piece A (fun t => emb lo (g k t)) (win k) z.1 z.2 ∈ chart τ := by
    intro z hz k
    exact piece_chart hR hτ (hg k) lo (mem k) (fun e a b => (hz.2 e a b).1)
      (fun e a b => (hz.2 e a b).2) hz.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z _ z' _ h
    rw [hF, hF]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    exact term_congr W (fun t => (h _ (mem k t)).1) (fun t => (h _ (mem k t)).2)
      (fun _ => Iff.rfl) (fun _ => Iff.rfl)
  · intro z hz a
    rw [hF, hF]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    exact term_rot hW.2.1 (charts z hz k).1 (charts z hz k).2 a
  · have each : ∀ k, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (normalizedExtension fun w => term W A (fun t => emb lo (g k t)) (win k)
          (replaceOn (n := n) A w).1 (replaceOn A w).2)
        (ambientChart {w | replaceOn A w ∈ IncrementPairs τ A r}) := fun k =>
      contDiffOn_term hW.1 A _ _ _ fun w hw => charts _ hw k
    have sum := (ContDiffOn.sum (s := Finset.univ) fun k _ => each k).div_const
      (Fintype.card ι : ℝ)
    refine sum.congr ?_
    rintro v ⟨h, _⟩
    simp only [normalizedExtension_of_ne _ h, hF]
    rfl
  · intro q hq q' hq' off
    rw [hF, show A.card = P.A.card from card_image_emb hR P lo]
    exact average_bound _ _ _ fun k => happ k q hq q' hq' off

/-- At the empty set the increment vanishes. -/
theorem local_empty {R n s r : ℕ} [NeZero R] {τ C agr : ℝ} {U : Config (Site R R) n → ℝ}
    (F : Config (Site R R) n → Config (Site R R) n → ℝ) (hF : ∀ q q', F q q' = 0) :
    let A : Finset (Site R R) := ∅
    (∀ z ∈ IncrementPairs (n := n) τ A r, ∀ z' ∈ IncrementPairs (n := n) τ A r,
      (∀ x ∈ neighbourhood A r, z.1 x = z'.1 x ∧ z.2 x = z'.2 x) →
      F z.1 z.2 = F z'.1 z'.2) ∧
    (∀ z ∈ IncrementPairs (n := n) τ A r, ∀ a : Amb n ≃ₗᵢ[ℝ] Amb n,
      F (rotConfig a z.1) (rotConfig a z.2) = F z.1 z.2) ∧
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (normalizedExtension fun w => F (replaceOn (n := n) A w).1 (replaceOn A w).2)
      (ambientChart {w | replaceOn A w ∈ IncrementPairs τ A r}) ∧
    ∀ q ∈ chart τ, ∀ q' ∈ chart τ, (∀ x ∉ A, q x = q' x) →
      |F q q' - (U q' - U q)| ≤ C * A.card * Real.exp (-agr * s) := by
  classical
  intro A
  refine ⟨fun z _ z' _ _ => by rw [hF, hF], fun z _ a => by rw [hF, hF], ?_, ?_⟩
  · refine (contDiffOn_const (c := (0 : ℝ))).congr fun v _ => ?_
    unfold normalizedExtension
    split_ifs
    · exact hF _ _
    · rfl
  · intro q _ q' _ off
    have e : q = q' := funext fun x => off x (Finset.notMem_empty x)
    simp [hF, e, A]

/-! ### The approximation on one grid -/

theorem val_ctr_add {T s l : ℕ} [NeZero T] (hT : Big s l T) {u : ℤ} (h₁ : -((s : ℤ) + 1) ≤ u)
    (h₂ : u ≤ 2 * l + s + 1) :
    (((((T / 2 : ℕ) : ZMod T) + (u : ZMod T))).val : ℤ) = (T / 2 : ℕ) + u := by
  have hT' : 400 * (s + l + 1) + 100 ≤ T := hT
  have e : ((T / 2 : ℕ) : ZMod T) + (u : ZMod T) = ((((T / 2 : ℕ) : ℤ) + u : ℤ) : ZMod T) := by
    rw [Int.cast_add, Int.cast_natCast]
  rw [e, ZMod.val_intCast]
  exact Int.emod_eq_of_lt (by omega) (by omega)

/-- The match of one axis: translation and reflection in a free axis, identity otherwise. -/
theorem axis_coord {R s l : ℕ} [NeZero R] (hR : Big s l R) (f e : Bool) (lo : ZMod R)
    (L u : ℤ) (hL : L ≤ 2 * l) (_hL0 : 0 ≤ L) (h₁ : -((s : ℤ) + 1) ≤ u) (h₂ : u ≤ L + s + 1)
    (hval : f = true → ((lo + (u : ZMod R)).val : ℤ) = lo.val + u) :
    (((if f then ((R / 2 : ℕ) : ZMod R) else lo) +
        (orient (e && f) L u : ZMod R)).val : ℤ) =
      (if (e && f) then -1 else 1) * ((lo + (u : ZMod R)).val : ℤ) +
        (if f then (if (e && f) then ((R / 2 : ℕ) : ℤ) + L + lo.val
          else ((R / 2 : ℕ) : ℤ) - lo.val) else 0) := by
  cases f
  · simp [orient]
  · rw [hval rfl]
    cases e
    · simp only [Bool.and_true, orient, Bool.false_eq_true, ↓reduceIte]
      rw [val_ctr_add hR h₁ (by omega)]
      ring
    · simp only [Bool.and_true, orient, ↓reduceIte]
      rw [val_ctr_add hR (by omega) (by omega)]
      ring

theorem approx_mix {R n s l s₀ : ℕ} [NeZero R] {τ C rate : ℝ} {U : Config (Site R R) n → ℝ}
    {P : Pat l} {lo : Site R R} {q q' : Config (Site R R) n} (hR : Big s l R) (hτ : 0 < τ)
    (hUU : IncrementMatch true τ C rate s₀ U U) (hs : s₀ ≤ s) (f e : Bool × Bool)
    (f₁ : f.1 = true → Free₁ s l (P.A.image (emb lo)))
    (f₂ : f.2 = true → Free₂ s l (P.A.image (emb lo)))
    (cq : q ∈ chart τ) (cq' : q' ∈ chart τ) (off : ∀ x ∉ P.A.image (emb lo), q x = q' x) :
    |term U (P.A.image (emb lo)) (mixMap s P lo f e) (rdWin (s + 1) P.L (mixPos lo f) false)
      q q' - (U q' - U q)| ≤ C * P.A.card * Real.exp (-rate * s) := by
  classical
  let ε : Bool × Bool := (e.1 && f.1, e.2 && f.2)
  let p : Site R R := mixPos lo f
  have hg := reads_rd hR P p false ε
  have hc := piece_chart hR hτ hg lo (N := Finset.univ) (fun _ => Finset.mem_univ _)
    (short_of_chart cq _) (short_of_chart cq' _) off
  have hL₁ := P.le₁
  have hL₂ := P.le₂
  have hR' : 400 * (s + l + 1) + 100 ≤ R := hR
  have read : ∀ t, rdWin (s + 1) P.L p false t →
      rd (s + 1) P.L p false ε t = orient2 ε P.L (rep2 p t) := by
    intro t ht
    have h : inWin (s + 1) P.L (rep2 p t) := ht
    exact congrArg (orient2 ε P.L)
      (Prod.ext (ret_of_mem h.1 h.2.1) (ret_of_mem h.2.2.1 h.2.2.2))
  have voff : ∀ t ∉ (P.flip ε).A.image (emb p),
      q (emb lo (rd (s + 1) P.L p false ε t)) =
        piece (P.A.image (emb lo)) (fun t => emb lo (rd (s + 1) P.L p false ε t))
          (rdWin (s + 1) P.L p false) q q' t := by
    intro t ht
    unfold piece
    refine (ite_eq_right ?_).symm
    rintro ⟨h₁, h₂⟩
    rw [emb_mem_image hR P lo (hg.box t)] at h₂
    refine ht (Finset.mem_image.2 ⟨rep2 p t, ?_, emb_rep2 _ _⟩)
    change rep2 p t ∈ P.A.image (orient2 ε P.L)
    refine Finset.mem_image.2 ⟨_, h₂, ?_⟩
    rw [read t h₁, orient2_self]
  have vnear : ∀ u ∈ near P s,
      q (emb lo (rd (s + 1) P.L p false ε (emb p (orient2 ε P.L u)))) = q (emb lo u) ∧
        piece (P.A.image (emb lo)) (fun t => emb lo (rd (s + 1) P.L p false ε t))
          (rdWin (s + 1) P.L p false) q q' (emb p (orient2 ε P.L u)) = q' (emb lo u) := by
    intro u hu
    have hu' : inWin (s + 1) P.L u := near_inWin hu (by omega)
    have w := inWin_orient2 ε hu'
    have er := rep2_emb hR p P w
    have hw : rdWin (s + 1) P.L p false (emb p (orient2 ε P.L u)) := by
      change inWin (s + 1) P.L (rep2 p (emb p (orient2 ε P.L u)))
      rw [er]
      exact w
    have k : rd (s + 1) P.L p false ε (emb p (orient2 ε P.L u)) = u := by
      rw [read _ hw, er, orient2_self]
    refine ⟨by rw [k], ?_⟩
    unfold piece
    split_ifs with h
    · exact congrArg (fun v => q' (emb lo v)) k
    · refine (congrArg (fun v => q (emb lo v)) k).trans (off _ fun m => h ⟨hw, ?_⟩)
      exact (congrArg (fun v => emb lo v ∈ P.A.image (emb lo)) k).mpr m
  have c₁ : ∀ u ∈ near P s, f.1 = true →
      ((lo.1 + (u.1 : ZMod R)).val : ℤ) = lo.1.val + u.1 := fun u hu h =>
    val_emb₁ (f₁ h) (near_inWin hu (by omega))
  have c₂ : ∀ u ∈ near P s, f.2 = true →
      ((lo.2 + (u.2 : ZMod R)).val : ℤ) = lo.2.val + u.2 := fun u hu h =>
    val_emb₂ (f₂ h) (near_inWin hu (by omega))
  let sign : Fin 2 → ℤ := ![if ε.1 then -1 else 1, if ε.2 then -1 else 1]
  let shift : Fin 2 → ℤ :=
    ![if f.1 then (if ε.1 then ((R / 2 : ℕ) : ℤ) + P.L.1 + lo.1.val
        else ((R / 2 : ℕ) : ℤ) - lo.1.val) else 0,
      if f.2 then (if ε.2 then ((R / 2 : ℕ) : ℤ) + P.L.2 + lo.2.val
        else ((R / 2 : ℕ) : ℤ) - lo.2.val) else 0]
  have moved₁ : (true = false ∨ sign 0 ≠ 1 ∨ shift 0 ≠ 0) → f.1 = true := by
    intro h
    cases hf : f.1
    · simp [sign, shift, ε, hf] at h
    · rfl
  have moved₂ : (true = false ∨ sign 1 ≠ 1 ∨ shift 1 ≠ 0) → f.2 = true := by
    intro h
    cases hf : f.2
    · simp [sign, shift, ε, hf] at h
    · rfl
  obtain ⟨m, hm, hag⟩ := exists_match (n := n) (s := s) hR hR P ε lo p true sign shift
    (fun j => by
      fin_cases j
      · change (if ε.1 then (-1 : ℤ) else 1) = 1 ∨ (if ε.1 then (-1 : ℤ) else 1) = -1
        split_ifs <;> simp
      · change (if ε.2 then (-1 : ℤ) else 1) = 1 ∨ (if ε.2 then (-1 : ℤ) else 1) = -1
        split_ifs <;> simp)
    (fun _ => rfl) (fun h => by simp at h)
    (by
      intro u hu x y a b j
      have hu' := near_inWin hu (W := (s : ℤ) + 1) (by omega)
      unfold inWin at hu'
      rw [ite_eq_left rfl]
      fin_cases j
      · exact axis_coord hR f.1 e.1 lo.1 P.L.1 u.1 hL₁ P.L₁_nonneg hu'.1
          (by omega) (c₁ u hu)
      · exact axis_coord hR f.2 e.2 lo.2 P.L.2 u.2 hL₂ P.L₂_nonneg hu'.2.2.1
          (by omega) (c₂ u hu))
    (by
      intro x hx j h a
      fin_cases j
      · have c := f₁ (moved₁ h) x hx
        unfold Clear at c
        change s + 1 ≤ x.1.val ∧ x.1.val + s + 2 ≤ R
        omega
      · have c := f₂ (moved₂ h) x hx
        unfold Clear at c
        change s + 1 ≤ x.2.val ∧ x.2.val + s + 2 ≤ R
        omega)
    (by
      intro y hy j _ h a
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
      change b ∈ P.A.image (orient2 ε P.L) at hb
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hb
      have md := P.mem d hd
      have w : inWin 0 P.L d := by
        unfold inWin
        omega
      have w' := inWin_orient2 ε w
      unfold inWin at w'
      fin_cases j
      · have hf := moved₁ (Or.inr h)
        have v := val_ctr_add hR (u := (orient2 ε P.L d).1) (by omega) (by omega)
        have ey : (emb p (orient2 ε P.L d)).1 =
            ((R / 2 : ℕ) : ZMod R) + ((orient2 ε P.L d).1 : ZMod R) := by
          simp [emb, p, mixPos, hf, ctr]
        rw [← ey] at v
        change s + 1 ≤ (emb p (orient2 ε P.L d)).1.val ∧
          (emb p (orient2 ε P.L d)).1.val + s + 2 ≤ R
        omega
      · have hf := moved₂ (Or.inr h)
        have v := val_ctr_add hR (u := (orient2 ε P.L d).2) (by omega) (by omega)
        have ey : (emb p (orient2 ε P.L d)).2 =
            ((R / 2 : ℕ) : ZMod R) + ((orient2 ε P.L d).2 : ZMod R) := by
          simp [emb, p, mixPos, hf, ctr]
        rw [← ey] at v
        change s + 1 ≤ (emb p (orient2 ε P.L d)).2.val ∧
          (emb p (orient2 ε P.L d)).2.val + s + 2 ≤ R
        omega)
  have key := approx_of_match hUU hs m hm (q₀ := q) (q₁ := q')
    (v₀ := fun t => q (emb lo (rd (s + 1) P.L p false ε t)))
    (v₁ := piece (P.A.image (emb lo)) (fun t => emb lo (rd (s + 1) P.L p false ε t))
      (rdWin (s + 1) P.L p false) q q') cq cq' hc.1 hc.2 off voff
    (hag _ _ fun u hu => (vnear u hu).1.symm) (hag _ _ fun u hu => (vnear u hu).2.symm)
  rw [← card_image_emb hR P lo]
  exact key

/-! ### The symmetries of the reference -/

section

variable {T n s l : ℕ} [NeZero T]

omit [NeZero T] in
theorem freeVal_sym (W : Config (Site T T) n → ℝ) (σ : Site T T ≃ Site T T) {P P' : Pat l}
    {lo lo' : Site T T} (E : Bool × Bool × Bool ≃ Bool × Bool × Bool)
    (hmap : ∀ k (t : Site T T), freeMap (T := T) s P' lo' k.1 k.2 t =
      σ (freeMap (T := T) s P lo (E k).1 (E k).2 t))
    (hwin : ∀ k (t : Site T T), rdWin (s + 1) P'.L (ctr T) k.1 t ↔
      rdWin (s + 1) P.L (ctr T) (E k).1 t)
    (hA : P'.A.image (emb lo') = (P.A.image (emb lo)).map σ.toEmbedding)
    (q q' : Config (Site T T) n) :
    freeVal W s lo' P' (q ∘ σ.symm) (q' ∘ σ.symm) = freeVal W s lo P q q' := by
  unfold freeVal
  congr 1
  refine Fintype.sum_equiv E _ _ fun k => ?_
  refine term_congr W (fun t => ?_) (fun t => ?_) (hwin k) (fun t => ?_)
  · rw [hmap, Function.comp_apply, Equiv.symm_apply_apply]
  · rw [hmap, Function.comp_apply, Equiv.symm_apply_apply]
  · rw [hmap, hA, Finset.mem_map' σ.toEmbedding (a := freeMap s P lo (E k).1 (E k).2 t)
      |>.symm]
    rfl

omit [NeZero T] in
/-- A torus symmetry moves the base point and the pattern, and permutes the orientations. -/
theorem incRef_symmetry (W : Config (Site T T) n → ℝ) (hT : Big s l T)
    (σ : Site T T ≃ Site T T) (hσ : TorusSymmetry σ) (P : Pat l) (lo : Site T T)
    (q q' : Config (Site T T) n) :
    incRef W s l ((P.A.image (emb lo)).map σ.toEmbedding) (q ∘ σ.symm) (q' ∘ σ.symm) =
      incRef W s l (P.A.image (emb lo)) q q' := by
  have finish : ∀ (P' : Pat l) (lo' : Site T T) (E : Bool × Bool × Bool ≃ Bool × Bool × Bool),
      (∀ k (t : Site T T), freeMap (T := T) s P' lo' k.1 k.2 t =
        σ (freeMap (T := T) s P lo (E k).1 (E k).2 t)) →
      (∀ k (t : Site T T), rdWin (s + 1) P'.L (ctr T) k.1 t ↔
        rdWin (s + 1) P.L (ctr T) (E k).1 t) →
      P'.A.image (emb lo') = (P.A.image (emb lo)).map σ.toEmbedding →
      incRef W s l ((P.A.image (emb lo)).map σ.toEmbedding) (q ∘ σ.symm) (q' ∘ σ.symm) =
        incRef W s l (P.A.image (emb lo)) q q' := by
    intro P' lo' E hmap hwin hA
    rw [← hA, incRef_eq hT, incRef_eq hT]
    exact freeVal_sym W σ E hmap hwin hA q q'
  have image : ∀ (P' : Pat l) (lo' : Site T T) (h : ℤ × ℤ → ℤ × ℤ), P'.A = P.A.image h →
      (∀ a, emb lo' (h a) = σ (emb lo a)) →
      P'.A.image (emb lo') = (P.A.image (emb lo)).map σ.toEmbedding := by
    intro P' lo' h e he
    rw [e, Finset.map_eq_image, Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun a _ => he a
  rcases hσ with ⟨a, h⟩ | h | h
  · have move : ∀ u, emb (lo + a) u = σ (emb lo u) := by
      intro u
      rw [h]
      refine Prod.ext ?_ ?_ <;>
        · simp only [emb, Prod.fst_add, Prod.snd_add]
          ring
    exact finish P (lo + a) (Equiv.refl _) (fun k t => move _) (fun _ _ => Iff.rfl)
      (image P (lo + a) id (by simp) move)
  · let lo' : Site T T := (-lo.1 - (P.L.1 : ZMod T), lo.2)
    have move : ∀ u, emb lo' (orient2 (true, false) P.L u) = σ (emb lo u) := by
      intro u
      rw [h]
      refine Prod.ext ?_ ?_
      · simp only [emb, lo', orient2, orient, ↓reduceIte, Int.cast_sub]
        ring
      · simp [emb, lo', orient2, orient]
    let E : Bool × Bool × Bool ≃ Bool × Bool × Bool :=
      Function.Involutive.toPerm (fun k => (k.1, !k.2.1, k.2.2)) fun k => by simp
    refine finish (P.flip (true, false)) lo' E (fun k t => ?_) (fun _ _ => Iff.rfl)
      (image _ lo' _ rfl move)
    change emb lo' (rd (s + 1) P.L (ctr T) k.1 k.2 t) =
      σ (emb lo (rd (s + 1) P.L (ctr T) k.1 (!k.2.1, k.2.2) t))
    rw [← move]
    unfold rd
    rw [orient2_orient2]
    simp
  · have move : ∀ u, emb lo.swap u.swap = σ (emb lo u) := by
      intro u
      rw [h]
      rfl
    have inv : Function.Involutive fun k : Bool × Bool × Bool => (!k.1, k.2.swap) :=
      fun k => by simp
    refine finish P.swap lo.swap (Function.Involutive.toPerm _ inv) (fun k t => ?_)
      (fun k t => ?_) (image _ _ _ rfl move)
    · obtain ⟨b, ε⟩ := k
      change emb lo.swap (rd (s + 1) P.L.swap (ctr T) b ε t) =
        σ (emb lo (rd (s + 1) P.L (ctr T) (!b) ε.swap t))
      rw [← move]
      refine congrArg (emb lo.swap) ?_
      cases b <;> rfl
    · obtain ⟨b, ε⟩ := k
      change inWin (s + 1) P.L.swap (sw b (rep2 (ctr T) t)) ↔
        inWin (s + 1) P.L (sw (!b) (rep2 (ctr T) t))
      cases b <;>
        · simp only [sw, inWin, Prod.fst_swap, Prod.snd_swap, Bool.not_false, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte]
          tauto

end

/-- A match of the empty set matches it with the empty set. -/
theorem match_empty {R R' S : ℕ} [NeZero R] [NeZero R'] {A' : Finset (Site R' R')}
    (m : Match (∅ : Finset (Site R R)) A' S) : A' = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
  have hn : x ∈ neighbourhood A' S := by
    simp only [neighbourhood, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨x, hx, by simp [siteDist]⟩
  have ex : (m.equiv (m.equiv.symm ⟨x, hn⟩)).val = x := by simp
  exact Finset.notMem_empty _ ((m.changed _).2 (ex.symm ▸ hx))

end CompactLocalIncrement

open CompactLocalIncrement in
/-- Local increments which are exactly equal on matches, P2:L1726–1729, L1769. -/
theorem CompactLocalIncrement.proof : CompactLocalIncrement.Stmt := by
  refine ⟨4, by norm_num, fun n _ C c agr τ _ _ _ hτ _ s₀ s l hs => ?_⟩
  intro r R' _ hR' U' hU' hMM hsym
  have big' : Big s l R' := big_of hR'
  have bool8 : Fintype.card (Bool × Bool × Bool) = 8 := rfl
  have bool4 : Fintype.card (Bool × Bool) = 4 := rfl
  refine ⟨incRef U' s l, fun A y hA => ?_, fun σ hσ A y hA z _ => ?_, ?_, ?_⟩
  · rcases A.eq_empty_or_nonempty with rfl | hne
    · exact local_empty _ fun q q' => incRef_of_not U' not_good_empty q q'
    obtain ⟨lo, P, rfl⟩ := good_of_subset_ball hA hne
    refine local_average hτ hU' big' P lo
      (fun k : Bool × Bool × Bool => rd (s + 1) P.L (ctr R') k.1 k.2)
      (fun k => rdWin (s + 1) P.L (ctr R') k.1) (fun k => reads_rd big' P _ _ _) _
      (fun q q' => ?_) (fun k q hq q' hq' off => ?_)
    · rw [incRef_eq big', bool8]
      rfl
    · exact approx_reference big' hτ hsym hMM hs lo hq hq' off k.1 k.2
  · rcases A.eq_empty_or_nonempty with rfl | hne
    · rw [Finset.map_empty, incRef_of_not U' not_good_empty, incRef_of_not U' not_good_empty]
    obtain ⟨lo, P, rfl⟩ := good_of_subset_ball hA hne
    exact incRef_symmetry U' big' σ hσ P lo z.1 z.2
  · intro A A' y S hA hS m _ z _ z' _ a a'
    rcases A.eq_empty_or_nonempty with rfl | hne
    · obtain rfl := match_empty m
      rw [incRef_of_not U' not_good_empty, incRef_of_not U' not_good_empty]
    obtain ⟨lo, P, rfl⟩ := good_of_subset_ball hA hne
    obtain ⟨lo', e, img, act, _, _⟩ := match_pattern m big' hS
    rw [incRef_eq big', img, incRef_eq big']
    exact freeVal_match U' big' hS m img act a a'
  intro R _ hR hRR U hU hUU hUU'
  have big : Big s l R := big_of hR
  refine ⟨incFine U U' s l, fun A y hA => ?_, ?_, ?_⟩
  · rcases A.eq_empty_or_nonempty with rfl | hne
    · exact local_empty _ fun q q' => incFine_of_not U U' not_good_empty q q'
    obtain ⟨lo, P, rfl⟩ := good_of_subset_ball hA hne
    by_cases free : Free₁ s l (P.A.image (emb lo)) ∧ Free₂ s l (P.A.image (emb lo))
    · refine local_average hτ hU' big P lo
        (fun k : Bool × Bool × Bool => rd (s + 1) P.L (ctr R') k.1 k.2)
        (fun k => rdWin (s + 1) P.L (ctr R') k.1) (fun k => reads_rd big' P _ _ _) _
        (fun q q' => ?_) (fun k q hq q' hq' off => ?_)
      · rw [incFine_free big U U' lo P free, bool8]
        rfl
      · exact approx_cross big big' hτ hRR hsym hUU' hs free.1 free.2 hq hq' off k.1 k.2
    · classical
      let f : Bool × Bool := (decide (Free₁ s l (P.A.image (emb lo))),
        decide (Free₂ s l (P.A.image (emb lo))))
      refine local_average hτ hU big P lo
        (fun k : Bool × Bool =>
          rd (s + 1) P.L (mixPos lo f) false (k.1 && f.1, k.2 && f.2))
        (fun _ => rdWin (s + 1) P.L (mixPos lo f) false) (fun k => reads_rd big P _ _ _) _
        (fun q q' => ?_) (fun k q hq q' hq' off => ?_)
      · rw [incFine_mix big U U' lo P f (by simp [f]) (by simp [f]) (by simpa [f] using free),
          bool4]
        rfl
      · exact approx_mix big hτ hUU hs f k (fun h => by simpa [f] using h)
          (fun h => by simpa [f] using h) hq hq' off
  · intro A A' y S hA hS m hm z _ z' _ a a'
    classical
    rcases A.eq_empty_or_nonempty with rfl | hne
    · obtain rfl := match_empty m
      rw [incFine_of_not U U' not_good_empty, incFine_of_not U U' not_good_empty]
    obtain ⟨lo, P, rfl⟩ := good_of_subset_ball hA hne
    obtain ⟨lo', e, img, act, same, _⟩ := match_pattern m big hS
    obtain ⟨i₁, i₂, k₁, k₂⟩ := same hm rfl
    by_cases free : Free₁ s l (P.A.image (emb lo)) ∧ Free₂ s l (P.A.image (emb lo))
    · have free' : Free₁ s l A' ∧ Free₂ s l A' := ⟨i₁.1 free.1, i₂.1 free.2⟩
      rw [img] at free'
      rw [incFine_free big U U' lo P free, img, incFine_free big U U' lo' _ free']
      exact freeVal_match U' big hS m img act a a'
    · let f : Bool × Bool := (decide (Free₁ s l (P.A.image (emb lo))),
        decide (Free₂ s l (P.A.image (emb lo))))
      have nf : ¬(f.1 = true ∧ f.2 = true) := by simpa [f] using free
      have g₁ : Free₁ s l ((P.flip e).A.image (emb lo')) ↔ f.1 = true := by
        rw [← img, ← i₁]
        simp [f]
      have g₂ : Free₂ s l ((P.flip e).A.image (emb lo')) ↔ f.2 = true := by
        rw [← img, ← i₂]
        simp [f]
      rw [incFine_mix big U U' lo P f (by simp [f]) (by simp [f]) nf, img,
        incFine_mix big U U' lo' (P.flip e) f g₁ g₂ nf]
      refine mixVal_match U big hS m img act f (fun h => ?_) (fun h => ?_) a a'
      · obtain ⟨x, y⟩ := k₁ (by simpa [f] using h)
        exact ⟨x, by rw [y, ZMod.natCast_zmod_val]⟩
      · obtain ⟨x, y⟩ := k₂ (by simpa [f] using h)
        exact ⟨x, by rw [y, ZMod.natCast_zmod_val]⟩
  · intro A A' y S hA hS m hm z _ z' _ a a'
    rcases A.eq_empty_or_nonempty with rfl | hne
    · obtain rfl := match_empty m
      rw [incFine_of_not U U' not_good_empty, incRef_of_not U' not_good_empty]
    obtain ⟨lo, P, rfl⟩ := good_of_subset_ball hA hne
    obtain ⟨lo', e, img, act, _, cross⟩ := match_pattern m big hS
    rw [incFine_free big U U' lo P (cross hm), img, incRef_eq big']
    exact freeVal_match U' big hS m img act a a'

end SigmaModel
