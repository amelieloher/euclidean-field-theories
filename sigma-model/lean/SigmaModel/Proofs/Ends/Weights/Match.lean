module

public import SigmaModel.Proofs.Ends.Weights.Transport
public import SigmaModel.Proofs.Ends.Geometry
public import SigmaModel.Proofs.Join.Cutoff.BoxShells

/-!
# `CompactReplacementWeights`: locality, matches and symmetries (P2:L1769)

The smoothed weights of one centre read the patch of radius `D` only, and two centres whose patches
correspond under a symmetry of the torus or under a match of neighbourhoods have the same weights.
The computed increments are compared on the way: a match of radius `S` restricts to a match of the
squares of radius `r` with reading radius `ρ` about centres deep inside.
-/

public section

open SigmaModel.Compact SigmaModel.Replace Set

namespace SigmaModel.CompactReplacementWeights

/-- The radii: `D` contains everything that the tests of squares of radius `≤ kf` read. -/
structure Dims (d : Tests) (kf ρ Dsw D : ℕ) : Prop where
  read : 2 * kf + ρ + 3 ≤ D
  run : Dsw + d.rcut + 2 ≤ D

/-! ### Small integers in a cyclic group -/

private theorem valMinAbs_small {N : ℕ} [NeZero N] (k : ℤ) (h : 2 * k.natAbs < N) :
    (k : ZMod N).valMinAbs = k :=
  (ZMod.valMinAbs_spec _ _).mpr ⟨rfl, by constructor <;> omega⟩

private theorem natAbs_valMinAbs_cast_le (N : ℕ) [NeZero N] (k : ℤ) :
    (k : ZMod N).valMinAbs.natAbs ≤ k.natAbs :=
  ZMod.natAbs_min_of_le_div_two N _ k (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le _)

private theorem val_add_small {N : ℕ} [NeZero N] (a : ZMod N) (k : ℤ) (S : ℕ) (h1 : S + 1 ≤ a.val)
    (h2 : a.val + S + 2 ≤ N) (hk : k.natAbs ≤ S) :
    ((a + (k : ZMod N)).val : ℤ) = a.val + k := by
  have h : a + (k : ZMod N) = (((a.val : ℤ) + k : ℤ) : ZMod N) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [h, ZMod.val_intCast]
  exact Int.emod_eq_of_lt (by omega) (by omega)

/-- The site with integer coordinates `o`. -/
private def pt (N : ℕ) (o : ℤ × ℤ) : Site N N := ((o.1 : ZMod N), (o.2 : ZMod N))

private theorem pt_add (N : ℕ) (o o' : ℤ × ℤ) : pt N (o + o') = pt N o + pt N o' := by
  simp [pt]

/-- The shortest integer offset from `y` to `x`. -/
private def lift {N : ℕ} (x y : Site N N) : ℤ × ℤ := ((x.1 - y.1).valMinAbs, (x.2 - y.2).valMinAbs)

private theorem add_lift {N : ℕ} [NeZero N] (x y : Site N N) : y + pt N (lift x y) = x := by
  simp [pt, lift, Prod.ext_iff]

private theorem lift_add_pt {N : ℕ} [NeZero N] (y : Site N N) (o : ℤ × ℤ)
    (h1 : 2 * o.1.natAbs < N) (h2 : 2 * o.2.natAbs < N) : lift (y + pt N o) y = o := by
  simp only [lift, pt, Prod.fst_add, Prod.snd_add, add_sub_cancel_left]
  rw [valMinAbs_small _ h1, valMinAbs_small _ h2]

private theorem mem_ball_lift {N D : ℕ} {x y : Site N N} :
    x ∈ ball y D ↔ (lift x y).1.natAbs ≤ D ∧ (lift x y).2.natAbs ≤ D := by
  rw [JoinCutoff.mem_ball_iff, JoinCutoff.radius_eq_maxDist]
  exact max_le_iff

/-! ### The identity: the weights read the patch only -/

/-- The identity of a patch. -/
@[expose] def idPatch {R : ℕ} (y : Site R R) (D r : ℕ) : PatchIso y y D r where
  e := Equiv.refl _
  dist _ _ := rfl
  centre _ := rfl
  mem _ := Iff.rfl

variable {R : ℕ} [NeZero R] {d : Tests} {Cw dstar C agr a : ℝ} {s kf ρ Dsw D r : ℕ}

/-- Two pairs which agree on the patch have the same computed increment. -/
private theorem increment_local {U : Config (Site R R) 3 → ℝ}
    {Δ : Finset (Site R R) → Config (Site R R) 3 → Config (Site R R) 3 → ℝ}
    (hΔ : LocalIncrement d.τ C agr s kf ρ U Δ) (hτ : 0 < d.τ) (hr : r ≤ kf) (hD : r + ρ ≤ D)
    {y : Site R R} {q q' p p' : Config (Site R R) 3}
    (hq : ∀ x ∈ ball y D, p x = q x) (hq' : ∀ x ∈ ball y D, p' x = q' x)
    (o : ∀ x ∉ ball y r, q' x = q x) (o' : ∀ x ∉ ball y r, p' x = p x)
    (n : ∀ e : Bond R, e.1 ∈ neighbourhood (ball y r) (ρ + 1) →
      e.tip ∈ neighbourhood (ball y r) (ρ + 1) → chord q e ≤ d.τ / 2 ∧ chord q' e ≤ d.τ / 2)
    (n' : ∀ e : Bond R, e.1 ∈ neighbourhood (ball y r) (ρ + 1) →
      e.tip ∈ neighbourhood (ball y r) (ρ + 1) → chord p e ≤ d.τ / 2 ∧ chord p' e ≤ d.τ / 2) :
    Δ (ball y r) q q' = Δ (ball y r) p p' := by
  have hA : ball y r ⊆ ball y kf := fun _ h => mem_ball_mono hr h
  refine (hΔ _ y hA).1 (q, q') (Sharp.mem_pairs hτ o n) (p, p') (Sharp.mem_pairs hτ o' n')
    fun x hx => ?_
  have hxD : x ∈ ball y D := mem_ball_mono hD (nbhd_ball_subset y r ρ hx)
  exact ⟨(hq x hxD).symm, (hq' x hxD).symm⟩

/-- Membership in the sharp set is read on the patch. -/
theorem sharpSet_reads {U : Config (Site R R) 3 → ℝ}
    {Δ : Finset (Site R R) → Config (Site R R) 3 → Config (Site R R) 3 → ℝ}
    (hΔ : LocalIncrement d.τ C agr s kf ρ U Δ) (hτ : 0 < d.τ) (hR : 3 ≤ R)
    (M : Dims d kf ρ Dsw D) (hr : r ≤ kf) (high : Bool) (y : Site R R)
    (P Q : Config (Site R R ⊕ Site R R) 3)
    (h : P ∘ patchSites y D r = Q ∘ patchSites y D r) :
    P ∈ sharpSet d Cw dstar ρ Dsw Δ high y r ↔ Q ∈ sharpSet d Cw dstar ρ Dsw Δ high y r := by
  have hread := M.read
  have key : ∀ P Q : Config (Site R R ⊕ Site R R) 3,
      P ∘ patchSites y D r = Q ∘ patchSites y D r →
      P ∈ sharpSet d Cw dstar ρ Dsw Δ high y r → Q ∈ sharpSet d Cw dstar ρ Dsw Δ high y r := by
    intro P Q h hP
    have e1 : ∀ x ∈ ball y D, (replaceOn (ball y r) Q).1 x = (replaceOn (ball y r) P).1 x :=
      fun x hx => (congrFun h (.inl ⟨x, hx⟩)).symm
    have e2 : ∀ x ∈ ball y D, (replaceOn (ball y r) Q).2 x = (replaceOn (ball y r) P).2 x := by
      intro x hx
      by_cases hc : x ∈ ball y r
      · simp only [replaceOn, hc, ite_true]
        exact (congrFun h (.inr ⟨x, hc⟩)).symm
      · simp only [replaceOn, hc, ite_false]
        exact (congrFun h (.inl ⟨x, hx⟩)).symm
    refine sharp_transport (idPatch y D r) hR hR (by omega) M.run
      (fun a => e1 a.val a.2) (fun a => e2 a.val a.2) (fun n n' => ?_) hP
    exact increment_local hΔ hτ hr (by omega) e1 e2 (replaceOn_off _ P) (replaceOn_off _ Q) n n'
  exact ⟨key P Q h, key Q P h.symm⟩

/-- The smoothed weight of the square `ball y r`. -/
@[expose] noncomputable def squareWeight (d : Tests) (Cw dstar a : ℝ) (ρ Dsw : ℕ)
    (Δ : Finset (Site R R) → Config (Site R R) 3 → Config (Site R R) 3 → ℝ)
    (high : Bool) (y : Site R R) (r : ℕ) (z : Config (Site R R ⊕ Site R R) 3) : ℝ :=
  weight a (sharpSet d Cw dstar ρ Dsw Δ high y r) z

/-- Weights of two centres with isometric patches and agreeing increments are equal. -/
private theorem squareWeight_iso {R' : ℕ} [NeZero R'] {U : Config (Site R R) 3 → ℝ}
    {U' : Config (Site R' R') 3 → ℝ}
    {Δ : Finset (Site R R) → Config (Site R R) 3 → Config (Site R R) 3 → ℝ}
    {Δ' : Finset (Site R' R') → Config (Site R' R') 3 → Config (Site R' R') 3 → ℝ}
    (hΔ : LocalIncrement d.τ C agr s kf ρ U Δ) (hΔ' : LocalIncrement d.τ C agr s kf ρ U' Δ')
    (hτ : 0 < d.τ) (hR : 3 ≤ R) (hR' : 3 ≤ R') (M : Dims d kf ρ Dsw D) (hr : r ≤ kf)
    (ha : 0 < a) (ha1 : a ≤ 1) {high : Bool} {y : Site R R} {y' : Site R' R'}
    (Φ : PatchIso y y' D r)
    (hinc : ∀ (q q' : Config (Site R R) 3) (p p' : Config (Site R' R') 3),
      (∀ a, p (Φ.e a).val = q a.val) → (∀ a, p' (Φ.e a).val = q' a.val) →
      (∀ x ∉ ball y r, q' x = q x) → (∀ x ∉ ball y' r, p' x = p x) →
      (∀ e : Bond R, e.1 ∈ neighbourhood (ball y r) (ρ + 1) →
        e.tip ∈ neighbourhood (ball y r) (ρ + 1) →
          chord q e ≤ d.τ / 2 ∧ chord q' e ≤ d.τ / 2) →
      (∀ e : Bond R', e.1 ∈ neighbourhood (ball y' r) (ρ + 1) →
        e.tip ∈ neighbourhood (ball y' r) (ρ + 1) →
          chord p e ≤ d.τ / 2 ∧ chord p' e ≤ d.τ / 2) →
      Δ (ball y r) q q' = Δ' (ball y' r) p p')
    {z : Config (Site R R ⊕ Site R R) 3} {z' : Config (Site R' R' ⊕ Site R' R') 3}
    (h1 : ∀ a, z' (.inl (Φ.e a).val) = z (.inl a.val))
    (h2 : ∀ a, a.val ∈ ball y r → z' (.inr (Φ.e a).val) = z (.inr a.val)) :
    squareWeight d Cw dstar a ρ Dsw Δ high y r z =
      squareWeight d Cw dstar a ρ Dsw Δ' high y' r z' := by
  have hread := M.read
  exact weight_sharp_eq ha ha1 Φ hR hR' (by omega) M.run
    (isClosed_sharpSet hτ rfl hΔ high y hr).measurableSet
    (isClosed_sharpSet hτ rfl hΔ' high y' hr).measurableSet
    (sharpSet_reads hΔ hτ hR M hr high y) (sharpSet_reads hΔ' hτ hR' M hr high y')
    hinc h1 h2

/-- The weight reads the old field on the patch and the new field on the square. -/
theorem squareWeight_local {U : Config (Site R R) 3 → ℝ}
    {Δ : Finset (Site R R) → Config (Site R R) 3 → Config (Site R R) 3 → ℝ}
    (hΔ : LocalIncrement d.τ C agr s kf ρ U Δ) (hτ : 0 < d.τ) (hR : 3 ≤ R)
    (M : Dims d kf ρ Dsw D) (hr : r ≤ kf) (ha : 0 < a) (ha1 : a ≤ 1) (high : Bool)
    (y : Site R R) (z z' : Config (Site R R ⊕ Site R R) 3)
    (h1 : ∀ x ∈ ball y D, z (.inl x) = z' (.inl x))
    (h2 : ∀ x ∈ ball y r, z (.inr x) = z' (.inr x)) :
    squareWeight d Cw dstar a ρ Dsw Δ high y r z =
      squareWeight d Cw dstar a ρ Dsw Δ high y r z' := by
  have hread := M.read
  refine squareWeight_iso hΔ hΔ hτ hR hR M hr ha ha1 (idPatch y D r)
    (fun q q' p p' hq hq' o o' n n' => ?_) (fun a => (h1 a.val a.2).symm)
    fun a ha => (h2 a.val ha).symm
  exact increment_local hΔ hτ hr (by omega) (fun x hx => hq ⟨x, hx⟩) (fun x hx => hq' ⟨x, hx⟩)
    o o' n n'

/-! ### Symmetries of the torus -/

omit [NeZero R] in
private theorem symmetry_maxDist {σ : Site R R ≃ Site R R} (hσ : TorusSymmetry σ)
    (x y : Site R R) : siteMaxDist (σ x) (σ y) = siteMaxDist x y := by
  rcases hσ with ⟨b, h⟩ | h | h
  · simp [siteMaxDist, h]
  · simp only [siteMaxDist, h]
    rw [show -x.1 - -y.1 = -(x.1 - y.1) by ring, ZMod.natAbs_valMinAbs_neg]
  · simp only [siteMaxDist, h]
    exact max_comm _ _

omit [NeZero R] in
private theorem symmetry_ball {σ : Site R R ≃ Site R R} (hσ : TorusSymmetry σ) (x y : Site R R)
    (k : ℕ) : σ x ∈ ball (σ y) k ↔ x ∈ ball y k := by
  rw [JoinCutoff.mem_ball_iff, JoinCutoff.mem_ball_iff, JoinCutoff.radius_eq_maxDist,
    JoinCutoff.radius_eq_maxDist, symmetry_maxDist hσ]

private def symmetryPatch {σ : Site R R ≃ Site R R} (hσ : TorusSymmetry σ) (y : Site R R)
    (D r : ℕ) : PatchIso y (σ y) D r where
  e := σ.subtypeEquiv fun x => (symmetry_ball hσ x y D).symm
  dist a b := symmetry_dist hσ a.val b.val
  centre _ := rfl
  mem a := symmetry_ball hσ a.val y r

/-- The weights are equivariant under the symmetries of the torus. -/
theorem squareWeight_symmetry {U : Config (Site R R) 3 → ℝ}
    {Δ : Finset (Site R R) → Config (Site R R) 3 → Config (Site R R) 3 → ℝ}
    (hΔ : LocalIncrement d.τ C agr s kf ρ U Δ) (hτ : 0 < d.τ) (hR : 3 ≤ R)
    (M : Dims d kf ρ Dsw D) (hr : r ≤ kf) (ha : 0 < a) (ha1 : a ≤ 1)
    {σ : Site R R ≃ Site R R} (hσ : TorusSymmetry σ)
    (heq : ∀ A y, A ⊆ ball y kf → ∀ z ∈ IncrementPairs (n := 3) d.τ A ρ,
      Δ (A.map σ.toEmbedding) (z.1 ∘ σ.symm) (z.2 ∘ σ.symm) = Δ A z.1 z.2)
    (high : Bool) (y : Site R R) (z : Config (Site R R ⊕ Site R R) 3) :
    squareWeight d Cw dstar a ρ Dsw Δ high (σ y) r (z ∘ Sum.map σ.symm σ.symm) =
      squareWeight d Cw dstar a ρ Dsw Δ high y r z := by
  have hread := M.read
  symm
  refine squareWeight_iso hΔ hΔ hτ hR hR M hr ha ha1 (symmetryPatch hσ y D r)
    (fun q q' p p' hq hq' o o' n n' => ?_)
    (fun a => by simp [symmetryPatch]) fun a _ => by simp [symmetryPatch]
  have hA : ball y r ⊆ ball y kf := fun _ h => mem_ball_mono hr h
  have hmap : (ball y r).map σ.toEmbedding = ball (σ y) r := by
    ext x
    obtain ⟨x, rfl⟩ := σ.surjective x
    rw [Finset.mem_map_equiv, Equiv.symm_apply_apply, symmetry_ball hσ]
  have hsub : neighbourhood (ball (σ y) r) ρ ⊆ ball (σ y) D := fun x hx =>
    mem_ball_mono (by omega) (nbhd_ball_subset (σ y) r ρ hx)
  have hpull : ∀ x ∈ ball (σ y) D, p x = q (σ.symm x) ∧ p' x = q' (σ.symm x) := by
    intro x hx
    obtain ⟨x, rfl⟩ := σ.surjective x
    have hx' := (symmetry_ball hσ x y D).mp hx
    rw [Equiv.symm_apply_apply]
    exact ⟨hq ⟨x, hx'⟩, hq' ⟨x, hx'⟩⟩
  have hp := Sharp.mem_pairs hτ o' n'
  have hpulled : (q ∘ σ.symm, q' ∘ σ.symm) ∈ IncrementPairs d.τ (ball (σ y) r) ρ := by
    refine ⟨fun x hx => ?_, fun e h1 h2 => ?_⟩
    · refine (o _ fun h => hx ?_).symm
      rw [← hmap, Finset.mem_map_equiv]
      exact h
    · have c1 : chord (q ∘ σ.symm) e = chord p e := by
        unfold chord
        rw [(hpull _ (hsub h1)).1, (hpull _ (hsub h2)).1]
        rfl
      have c2 : chord (q' ∘ σ.symm) e = chord p' e := by
        unfold chord
        rw [(hpull _ (hsub h1)).2, (hpull _ (hsub h2)).2]
        rfl
      change chord (q ∘ σ.symm) e < d.τ ∧ chord (q' ∘ σ.symm) e < d.τ
      rw [c1, c2]
      exact hp.2 e h1 h2
  have h1 := heq (ball y r) y hA (q, q') (Sharp.mem_pairs hτ o n)
  rw [hmap] at h1
  rw [← h1]
  refine (hΔ (ball (σ y) r) (σ y) fun _ h => mem_ball_mono hr h).1 _ hpulled (p, p') hp
    fun x hx => ?_
  exact ⟨(hpull x (hsub hx)).1.symm, (hpull x (hsub hx)).2.symm⟩

/-! ### Matches of neighbourhoods -/

section Matched

variable {R' : ℕ} [NeZero R'] {A : Finset (Site R R)} {A' : Finset (Site R' R')} {S : ℕ}

/-- The offset turned by the signs of the match. -/
private def turn (m : Match A A' S) (o : ℤ × ℤ) : ℤ × ℤ := (m.sign 0 * o.1, m.sign 1 * o.2)

private theorem turn_natAbs (m : Match A A' S) (o : ℤ × ℤ) :
    (turn m o).1.natAbs = o.1.natAbs ∧ (turn m o).2.natAbs = o.2.natAbs := by
  constructor
  · rcases m.sign_ok 0 with h | h <;> simp [turn, h]
  · rcases m.sign_ok 1 with h | h <;> simp [turn, h]

private theorem turn_turn (m : Match A A' S) (o : ℤ × ℤ) : turn m (turn m o) = o := by
  have h : ∀ j, m.sign j * m.sign j = 1 := fun j => by
    rcases m.sign_ok j with h | h <;> simp [h]
  simp [turn, ← mul_assoc, h]

private theorem near_add {u : Site R R} (hu : u ∈ A) (o : ℤ × ℤ) {t : ℕ}
    (ho : o.1.natAbs + o.2.natAbs ≤ t) : u + pt R o ∈ neighbourhood A t := by
  refine mem_nbhd.mpr ⟨u, hu, ?_⟩
  unfold siteDist
  simp only [pt, Prod.fst_add, Prod.snd_add, add_sub_cancel_left]
  have h1 := natAbs_valMinAbs_cast_le R o.1
  have h2 := natAbs_valMinAbs_cast_le R o.2
  omega

/-- One coordinate of the image of `u + o` for `u` in the matched set. -/
private theorem match_coord (m : Match A A' S) {u : Site R R} (hu : u ∈ A) (o : ℤ × ℤ)
    (h : u + pt R o ∈ neighbourhood A S) (hu' : u ∈ neighbourhood A S)
    (ho : o.1.natAbs + o.2.natAbs ≤ S) :
    (m.equiv ⟨_, h⟩).val = (m.equiv ⟨u, hu'⟩).val + pt R' (turn m o) := by
  have c1 := m.coordinate ⟨_, h⟩
  have c2 := m.coordinate ⟨u, hu'⟩
  have coord : ∀ (j : Fin 2) (x : Site R R) (hx : x ∈ neighbourhood A S),
      let a : Fin 2 → ℤ := ![(x.1.val : ℤ), (x.2.val : ℤ)]
      let y := (m.equiv ⟨x, hx⟩).val
      let b : Fin 2 → ℤ := ![(y.1.val : ℤ), (y.2.val : ℤ)]
      (b j : ZMod R') = ((m.sign j * a j + m.shift j : ℤ) : ZMod R') := by
    intro j x hx a y b
    have c := m.coordinate ⟨x, hx⟩ j
    split at c
    · exact congrArg (fun k : ℤ => (k : ZMod R')) c
    · exact c
  have one : ∀ (j : Fin 2) (k : ℤ), k.natAbs ≤ S →
      let w : Fin 2 → ZMod R := ![u.1, u.2]
      let x : Fin 2 → ZMod R := ![(u + pt R o).1, (u + pt R o).2]
      let y := (m.equiv ⟨_, h⟩).val
      let y₀ := (m.equiv ⟨u, hu'⟩).val
      x j = w j + (k : ZMod R) →
      (![y.1, y.2] : Fin 2 → ZMod R') j =
        (![y₀.1, y₀.2] : Fin 2 → ZMod R') j + ((m.sign j * k : ℤ) : ZMod R') := by
    intro j k hk w x y y₀ hx
    by_cases hm : m.sameGrid = false ∨ m.sign j ≠ 1 ∨ m.shift j ≠ 0
    · have marg := m.margin u hu j hm
      have hval : ((x j).val : ℤ) = (w j).val + k := by
        rw [hx]
        refine val_add_small _ _ S ?_ ?_ hk <;> fin_cases j <;> simp [w] at marg ⊢ <;> omega
      have d1 := coord j _ h
      have d2 := coord j u hu'
      have e1 : (![y.1, y.2] : Fin 2 → ZMod R') j =
          ((m.sign j * (x j).val + m.shift j : ℤ) : ZMod R') := by
        fin_cases j <;> simpa [x, y] using d1
      have e2 : (![y₀.1, y₀.2] : Fin 2 → ZMod R') j =
          ((m.sign j * (w j).val + m.shift j : ℤ) : ZMod R') := by
        fin_cases j <;> simpa [w, y₀] using d2
      rw [e1, e2, hval]
      push_cast
      ring
    · push Not at hm
      obtain ⟨hs, h1, h0⟩ := hm
      have hs' : m.sameGrid = true := by simpa using hs
      have hRR := m.same_side hs'
      have d1 := m.coordinate ⟨_, h⟩ j
      have d2 := m.coordinate ⟨u, hu'⟩ j
      simp only [hs', ite_true, h1, h0, one_mul, add_zero] at d1 d2
      subst hRR
      have inj : ∀ b c : ZMod R, (b.val : ℤ) = c.val → b = c := fun b c h =>
        ZMod.val_injective R (by exact_mod_cast h)
      have e1 : (![y.1, y.2] : Fin 2 → ZMod R) j = x j := by
        fin_cases j <;> exact inj _ _ (by simpa [x, y] using d1)
      have e2 : (![y₀.1, y₀.2] : Fin 2 → ZMod R) j = w j := by
        fin_cases j <;> exact inj _ _ (by simpa [w, y₀] using d2)
      rw [e1, e2, hx, h1, one_mul]
  refine Prod.ext ?_ ?_
  · simpa [pt, turn] using one 0 o.1 (by omega) (by simp [pt])
  · simpa [pt, turn] using one 1 o.2 (by omega) (by simp [pt])

/-- A site of the patch about a deep centre is a base point of the matched set plus a short
offset. -/
private theorem deep_split {D : ℕ} (hD : 2 * D ≤ S) {y : Site R R}
    (hy : y ∈ neighbourhood A (S - 2 * D)) :
    ∃ u ∈ A, ∃ w : ℤ × ℤ, y = u + pt R w ∧ w.1.natAbs + w.2.natAbs + 2 * D ≤ S := by
  obtain ⟨u, hu, hd⟩ := mem_nbhd.mp hy
  refine ⟨u, hu, lift y u, (add_lift y u).symm, ?_⟩
  change siteDist y u + 2 * D ≤ S
  omega

private theorem deep_mem {D : ℕ} (hD : 2 * D ≤ S) {y x : Site R R}
    (hy : y ∈ neighbourhood A (S - 2 * D)) (hx : x ∈ ball y D) : x ∈ neighbourhood A S := by
  obtain ⟨u, hu, w, hw, hn⟩ := deep_split hD hy
  have hv := mem_ball_lift.mp hx
  have h : x = u + pt R (w + lift x y) := by
    rw [pt_add, ← add_assoc, ← hw, add_lift]
  rw [h]
  refine near_add hu _ ?_
  have h1 := Int.natAbs_add_le w.1 (lift x y).1
  have h2 := Int.natAbs_add_le w.2 (lift x y).2
  simp only [Prod.fst_add, Prod.snd_add]
  omega

/-- The match moves the patch rigidly. -/
private theorem match_patch (m : Match A A' S) {D : ℕ} (hD : 2 * D ≤ S) {y x : Site R R}
    (hy : y ∈ neighbourhood A (S - 2 * D)) (hx : x ∈ ball y D)
    (hxS : x ∈ neighbourhood A S) (hyS : y ∈ neighbourhood A S) :
    (m.equiv ⟨x, hxS⟩).val = (m.equiv ⟨y, hyS⟩).val + pt R' (turn m (lift x y)) := by
  obtain ⟨u, hu, w, hw, hn⟩ := deep_split hD hy
  have hv := mem_ball_lift.mp hx
  have hu' : u ∈ neighbourhood A S := mem_nbhd.mpr ⟨u, hu, by
    rw [(Bg.PathGeometry.dist_zero_iff _ _).mpr rfl]
    exact Nat.zero_le _⟩
  have h1 := Int.natAbs_add_le w.1 (lift x y).1
  have h2 := Int.natAbs_add_le w.2 (lift x y).2
  have hsum : (w + lift x y).1.natAbs + (w + lift x y).2.natAbs ≤ S := by
    simp only [Prod.fst_add, Prod.snd_add]
    omega
  have hx' : x = u + pt R (w + lift x y) := by
    rw [pt_add, ← add_assoc, ← hw, add_lift]
  have key : ∀ (z : Site R R) (o : ℤ × ℤ) (hz : z ∈ neighbourhood A S), z = u + pt R o →
      o.1.natAbs + o.2.natAbs ≤ S →
      (m.equiv ⟨z, hz⟩).val = (m.equiv ⟨u, hu'⟩).val + pt R' (turn m o) := by
    rintro z o hz rfl ho
    exact match_coord m hu o hz hu' ho
  rw [key x _ hxS hx' hsum, key y w hyS hw (by omega), add_assoc, ← pt_add]
  congr 2
  simp [turn, mul_add]

/-- The match as an isometry of the patches about a deep centre. -/
private theorem exists_match_patch (m : Match A A' S) {D r : ℕ} (hD : 2 * D ≤ S)
    (hR : 100 * (D + 1) ≤ R) (hR' : 100 * (D + 1) ≤ R') {y : Site R R}
    (hy : y ∈ neighbourhood A (S - 2 * D)) (hyS : y ∈ neighbourhood A S) :
    ∃ Φ : PatchIso y (m.equiv ⟨y, hyS⟩).val D r,
      ∀ a, (Φ.e a).val = (m.equiv ⟨a.val, deep_mem hD hy a.2⟩).val := by
  set y' := (m.equiv ⟨y, hyS⟩).val with hy'
  have himg : ∀ a : {x // x ∈ ball y D}, (m.equiv ⟨a.val, deep_mem hD hy a.2⟩).val =
      y' + pt R' (turn m (lift a.val y)) := fun a => match_patch m hD hy a.2 _ hyS
  have hsmall : ∀ a : {x // x ∈ ball y D},
      (lift a.val y).1.natAbs ≤ D ∧ (lift a.val y).2.natAbs ≤ D := fun a => mem_ball_lift.mp a.2
  have hlift : ∀ a : {x // x ∈ ball y D},
      lift (m.equiv ⟨a.val, deep_mem hD hy a.2⟩).val y' = turn m (lift a.val y) := by
    intro a
    have h1 := hsmall a
    have h2 := turn_natAbs m (lift a.val y)
    rw [himg a]
    exact lift_add_pt y' _ (by omega) (by omega)
  have hball : ∀ (a : {x // x ∈ ball y D}) (k : ℕ),
      (m.equiv ⟨a.val, deep_mem hD hy a.2⟩).val ∈ ball y' k ↔ a.val ∈ ball y k := by
    intro a k
    rw [mem_ball_lift, mem_ball_lift, hlift a, (turn_natAbs m _).1, (turn_natAbs m _).2]
  let f : {x // x ∈ ball y D} → {x // x ∈ ball y' D} := fun a =>
    ⟨(m.equiv ⟨a.val, deep_mem hD hy a.2⟩).val, (hball a D).mpr a.2⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      have := m.equiv.injective (Subtype.ext (Subtype.mk.inj h))
      exact Subtype.ext (Subtype.mk.inj this)
    · rintro ⟨b, hb⟩
      have hv := mem_ball_lift.mp hb
      have ht := turn_natAbs m (lift b y')
      have hlx : lift (y + pt R (turn m (lift b y'))) y = turn m (lift b y') :=
        lift_add_pt y _ (by omega) (by omega)
      have hx : y + pt R (turn m (lift b y')) ∈ ball y D := by
        rw [mem_ball_lift, hlx, ht.1, ht.2]
        exact hv
      refine ⟨⟨_, hx⟩, Subtype.ext ?_⟩
      change (m.equiv ⟨_, deep_mem hD hy hx⟩).val = b
      rw [himg ⟨_, hx⟩, hlx, turn_turn, add_lift]
  refine ⟨⟨Equiv.ofBijective f hf, fun a b => ?_, fun _ => rfl, fun a => hball a r⟩,
    fun _ => rfl⟩
  change siteDist (m.equiv ⟨a.val, deep_mem hD hy a.2⟩).val
    (m.equiv ⟨b.val, deep_mem hD hy b.2⟩).val = siteDist a.val b.val
  have ha := hsmall a
  have hb := hsmall b
  -- both distances are the lengths of the difference of the offsets
  have dist : ∀ (N : ℕ) [NeZero N], 100 * (D + 1) ≤ N → ∀ (c : Site N N) (o o' : ℤ × ℤ),
      o.1.natAbs ≤ D → o.2.natAbs ≤ D → o'.1.natAbs ≤ D → o'.2.natAbs ≤ D →
      siteDist (c + pt N o) (c + pt N o') = (o.1 - o'.1).natAbs + (o.2 - o'.2).natAbs := by
    intro N _ hN c o o' h1 h2 h3 h4
    unfold siteDist
    simp only [pt, Prod.fst_add, Prod.snd_add, add_sub_add_left_eq_sub, ← Int.cast_sub]
    rw [valMinAbs_small _ (by omega), valMinAbs_small _ (by omega)]
  have ta := turn_natAbs m (lift a.val y)
  have tb := turn_natAbs m (lift b.val y)
  rw [himg a, himg b,
    dist R' hR' y' _ _ (by omega) (by omega) (by omega) (by omega)]
  conv_rhs => rw [← add_lift a.val y, ← add_lift b.val y]
  rw [dist R hR y _ _ ha.1 ha.2 hb.1 hb.2]
  congr 1
  · rcases m.sign_ok 0 with h | h <;> simp only [turn, h] <;> omega
  · rcases m.sign_ok 1 with h | h <;> simp only [turn, h] <;> omega

/-- The restriction of a match to a square well inside, with the reading radius of the
increment. -/
private theorem exists_match_square (m : Match A A' S) {D r : ℕ} (hD : 2 * D ≤ S)
    (hrD : r + ρ ≤ D) {y : Site R R} (hy : y ∈ neighbourhood A (S - 2 * D))
    (hyS : y ∈ neighbourhood A S) (Φ : PatchIso y (m.equiv ⟨y, hyS⟩).val D r)
    (hΦ : ∀ a, (Φ.e a).val = (m.equiv ⟨a.val, deep_mem hD hy a.2⟩).val) :
    ∃ m₂ : Match (ball y r) (ball (m.equiv ⟨y, hyS⟩).val r) ρ, m₂.sameGrid = m.sameGrid ∧
      ∀ x : neighbourhood (ball y r) ρ, ∃ h : x.val ∈ ball y D,
        (m₂.equiv x).val = (Φ.e ⟨x.val, h⟩).val := by
  have hsub : ∀ x ∈ neighbourhood (ball y r) ρ, x ∈ ball y D := fun x hx =>
    mem_ball_mono hrD (nbhd_ball_subset y r ρ hx)
  have hsub' : ∀ x ∈ neighbourhood (ball (m.equiv ⟨y, hyS⟩).val r) ρ,
      x ∈ ball (m.equiv ⟨y, hyS⟩).val D := fun x hx =>
    mem_ball_mono hrD (nbhd_ball_subset _ r ρ hx)
  have hr : r ≤ D := by omega
  let e : neighbourhood (ball y r) ρ ≃ neighbourhood (ball (m.equiv ⟨y, hyS⟩).val r) ρ :=
    { toFun := fun x => ⟨(Φ.e ⟨x.val, hsub _ x.2⟩).val,
        (Φ.mem_nbhd_iff hr ρ _).mpr x.2⟩
      invFun := fun x => ⟨(Φ.e.symm ⟨x.val, hsub' _ x.2⟩).val,
        (Φ.mem_nbhd_iff hr ρ _).mp (by rw [Φ.e.apply_symm_apply]; exact x.2)⟩
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  -- the margins at the centres of the squares
  obtain ⟨u, hu, w, hw, hn⟩ := deep_split hD hy
  have huS : u ∈ neighbourhood A S := mem_nbhd.mpr ⟨u, hu, by
    rw [(Bg.PathGeometry.dist_zero_iff _ _).mpr rfl]
    exact Nat.zero_le _⟩
  have hbound : ∀ o o' : ℤ × ℤ, o.1.natAbs + o.2.natAbs + 2 * D ≤ S → o'.1.natAbs ≤ r →
      o'.2.natAbs ≤ r → (o + o').1.natAbs ≤ S - D ∧ (o + o').2.natAbs ≤ S - D := by
    intro o o' h h1 h2
    have k1 := Int.natAbs_add_le o.1 o'.1
    have k2 := Int.natAbs_add_le o.2 o'.2
    simp only [Prod.fst_add, Prod.snd_add]
    omega
  have inner : ∀ (N : ℕ) [NeZero N] (c : ZMod N) (k : ℤ), S + 1 ≤ c.val → c.val + S + 2 ≤ N →
      k.natAbs ≤ S - D → ρ + 1 ≤ (c + (k : ZMod N)).val ∧ (c + (k : ZMod N)).val + ρ + 2 ≤ N := by
    intro N _ c k h1 h2 hk
    have h := val_add_small c k S h1 h2 (by omega)
    omega
  refine ⟨⟨e, fun x => (Φ.mem ⟨x.val, hsub _ x.2⟩).symm, fun x x' => ?_, m.sign, m.shift,
    m.sign_ok, m.sameGrid, m.same_side, m.cross, fun x j => ?_, fun x hx j hj => ?_,
    fun z hz j hs hj => ?_⟩, rfl, fun x => ⟨hsub _ x.2, rfl⟩⟩
  · change siteDist (Φ.e _).val (Φ.e _).val = 1 ↔ _
    rw [Φ.dist]
  · have c := m.coordinate ⟨x.val, deep_mem hD hy (hsub _ x.2)⟩ j
    have he : (e x).val = (m.equiv ⟨x.val, deep_mem hD hy (hsub _ x.2)⟩).val := hΦ _
    simp only [he]
    exact c
  · have hv := mem_ball_lift.mp hx
    have hx' : x = u + pt R (w + lift x y) := by
      rw [pt_add, ← add_assoc, ← hw, add_lift]
    have hb := hbound w (lift x y) hn hv.1 hv.2
    have marg := m.margin u hu j hj
    rw [hx']
    fin_cases j
    · simp only [Fin.zero_eta, Matrix.cons_val_zero] at marg ⊢
      exact inner R u.1 _ marg.1 marg.2 hb.1
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one] at marg ⊢
      exact inner R u.2 _ marg.1 marg.2 hb.2
  · have hv := mem_ball_lift.mp hz
    have hmu : (m.equiv ⟨u, huS⟩).val ∈ A' := (m.changed _).mp hu
    have hy' : (m.equiv ⟨y, hyS⟩).val = (m.equiv ⟨u, huS⟩).val + pt R' (turn m w) := by
      have key : ∀ (z : Site R R) (hz : z ∈ neighbourhood A S), z = u + pt R w →
          (m.equiv ⟨z, hz⟩).val = (m.equiv ⟨u, huS⟩).val + pt R' (turn m w) := by
        rintro z hz rfl
        exact match_coord m hu w hz huS (by omega)
      exact key y hyS hw
    have hz' : z = (m.equiv ⟨u, huS⟩).val +
        pt R' (turn m w + lift z (m.equiv ⟨y, hyS⟩).val) := by
      rw [pt_add, ← add_assoc, ← hy', add_lift]
    have ht := turn_natAbs m w
    have hb := hbound (turn m w) (lift z (m.equiv ⟨y, hyS⟩).val) (by omega) hv.1 hv.2
    have marg := m.target_margin _ hmu j hs hj
    rw [hz']
    fin_cases j
    · simp only [Fin.zero_eta, Matrix.cons_val_zero] at marg ⊢
      exact inner R' _ _ marg.1 marg.2 hb.1
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one] at marg ⊢
      exact inner R' _ _ marg.1 marg.2 hb.2

/-- The weights about deep centres which correspond under a match agree. -/
theorem squareWeight_match {U : Config (Site R R) 3 → ℝ} {U' : Config (Site R' R') 3 → ℝ}
    {Δ : Finset (Site R R) → Config (Site R R) 3 → Config (Site R R) 3 → ℝ}
    {Δ' : Finset (Site R' R') → Config (Site R' R') 3 → Config (Site R' R') 3 → ℝ}
    (hΔ : LocalIncrement d.τ C agr s kf ρ U Δ) (hΔ' : LocalIncrement d.τ C agr s kf ρ U' Δ')
    (hτ : 0 < d.τ) (M : Dims d kf ρ Dsw D) (hR : 100 * (D + 1) ≤ R) (hR' : 100 * (D + 1) ≤ R')
    (ha : 0 < a) (ha1 : a ≤ 1) {same : Bool} (hagree : IncrementsAgree d.τ kf ρ same Δ Δ')
    (m : Match A A' S) (hm : m.sameGrid = same) (hD : 2 * D ≤ S) (high : Bool) (hr : r ≤ kf)
    (y : neighbourhood A S) (hy : y.val ∈ neighbourhood A (S - 2 * D))
    (z : Config (Site R R ⊕ Site R R) 3) (z' : Config (Site R' R' ⊕ Site R' R') 3)
    (hz : ∀ x : neighbourhood A S, z (.inl x.val) = z' (.inl (m.equiv x).val) ∧
      z (.inr x.val) = z' (.inr (m.equiv x).val)) :
    squareWeight d Cw dstar a ρ Dsw Δ high y.val r z =
      squareWeight d Cw dstar a ρ Dsw Δ' high (m.equiv y).val r z' := by
  have hread := M.read
  obtain ⟨Φ, hΦ⟩ := exists_match_patch m (r := r) hD hR hR' hy y.2
  obtain ⟨m₂, hm₂, he⟩ := exists_match_square (ρ := ρ) m hD (by omega) hy y.2 Φ hΦ
  refine squareWeight_iso hΔ hΔ' hτ (by omega) (by omega) M hr ha ha1 Φ
    (fun q q' p p' hq hq' o o' n n' => ?_) (fun a => ?_) fun a _ => ?_
  · have hagr : ∀ (q : Config (Site R R) 3) (p : Config (Site R' R') 3),
        (∀ a, p (Φ.e a).val = q a.val) → m₂.agree q p := by
      intro q p h x
      obtain ⟨hx, e⟩ := he x
      rw [e]
      exact (h ⟨x.val, hx⟩).symm
    exact hagree (ball y.val r) _ y.val ρ (fun _ h => mem_ball_mono hr h) le_rfl m₂
      (hm₂.trans hm) (q, q') (Sharp.mem_pairs hτ o n) (p, p') (Sharp.mem_pairs hτ o' n')
      (hagr q p hq) (hagr q' p' hq')
  · rw [hΦ]
    exact ((hz ⟨a.val, _⟩).1).symm
  · rw [hΦ]
    exact ((hz ⟨a.val, _⟩).2).symm

end Matched

end SigmaModel.CompactReplacementWeights
