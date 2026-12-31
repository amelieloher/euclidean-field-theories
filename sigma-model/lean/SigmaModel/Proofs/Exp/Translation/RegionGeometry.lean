module

public import SigmaModel.Proofs.Exp.Translation.Geometry
public import SigmaModel.Proofs.Exp.Translation.Kernels

/-! Regions, marks and selected rows in WeightTranslation (L1232–L1241, L1752). -/

public section

open scoped Classical Matrix

namespace SigmaModel.ExpTranslation

abbrev edgeEquiv (a : Lattice) : EdgeOf Lattice ≃ EdgeOf Lattice :=
  Equiv.prodCongr (Equiv.addRight a) (Equiv.refl (Fin 2))

abbrev rowEquiv (a : Lattice) : RowOf Lattice ≃ RowOf Lattice :=
  Equiv.prodCongr (Equiv.refl (Fin 2)) (edgeEquiv a)

abbrev markEquiv (g : StepGrid) (a : Lattice) : Mark Lattice Lattice ≃ Mark Lattice Lattice :=
  Equiv.sumCongr (edgeEquiv (g.mat *ᵥ a))
    (Equiv.sumCongr (Equiv.addRight a) (edgeEquiv a))

abbrev affineEquiv (g : StepGrid) (a : Lattice) :
    RowOf Lattice ⊕ Lattice ≃ RowOf Lattice ⊕ Lattice :=
  Equiv.sumCongr (rowEquiv (g.mat *ᵥ a)) (Equiv.addRight a)

theorem mem_image_equiv {I J : Type} [DecidableEq J] (e : I ≃ J) (P : Finset I) (x : I) :
    e x ∈ P.image e ↔ x ∈ P := by
  classical
  simp only [Finset.mem_image, e.injective.eq_iff, exists_eq_right]

/-- A finite index equivalence furnished by a membership identity. -/
@[expose] noncomputable def regionEquiv {I J : Type} (e : I ≃ J) (P : Finset I) (Q : Finset J)
    (h : ∀ x, x ∈ P ↔ e x ∈ Q) : P ≃ Q := e.subtypeEquiv h

theorem image_filter_equiv {I J : Type} [DecidableEq J] (e : I ≃ J) (P : Finset I)
    (p : I → Prop) (q : J → Prop) [DecidablePred p] [DecidablePred q] (h : ∀ x, q (e x) ↔ p x) :
    (P.image e).filter q = (P.filter p).image e := by
  classical
  ext z
  obtain ⟨x, rfl⟩ := e.surjective z
  simp only [Finset.mem_filter, mem_image_equiv, h]

@[simp] theorem siteOf_shift (g : StepGrid) (a Y k : Lattice) :
    Periods.plane.siteOf g Periods.plane (Y + a) k =
      Periods.plane.siteOf g Periods.plane Y k + g.mat *ᵥ a := by
  change g.mat *ᵥ (Y + a) + k = g.mat *ᵥ Y + k + g.mat *ᵥ a
  rw [Matrix.mulVec_add]
  abel

@[simp] theorem blockOf_shift {g : StepGrid} (hg : g.IsLawful) (a x : Lattice) :
    Periods.plane.blockOf g Periods.plane (x + g.mat *ᵥ a) =
      Periods.plane.blockOf g Periods.plane x + a := hg.index_add x a

theorem sitesOf_shift (g : StepGrid) (a : Lattice) (B : Finset Lattice) :
    sitesOf g Periods.plane Periods.plane (B.image (siteShift a)) =
      (sitesOf g Periods.plane Periods.plane B).image (siteShift (g.mat *ᵥ a)) := by
  classical
  ext x
  simp only [sitesOf, Finset.mem_biUnion, Finset.mem_image, siteShift]
  constructor
  · rintro ⟨Y, ⟨y, hy, rfl⟩, k, hk, rfl⟩
    exact ⟨_, ⟨y, hy, k, hk, rfl⟩, (siteOf_shift g a y k).symm⟩
  · rintro ⟨z, ⟨Y, hY, k, hk, rfl⟩, rfl⟩
    exact ⟨_, ⟨Y, hY, rfl⟩, k, hk, siteOf_shift g a Y k⟩

theorem blocksOf_shift {g : StepGrid} (hg : g.IsLawful) (a : Lattice) (P : Finset Lattice) :
    blocksOf g Periods.plane Periods.plane (P.image (siteShift (g.mat *ᵥ a))) =
      (blocksOf g Periods.plane Periods.plane P).image (siteShift a) := by
  classical
  ext z
  simp only [blocksOf, Finset.mem_image, siteShift]
  constructor
  · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨_, ⟨y, hy, rfl⟩, (blockOf_shift hg a y).symm⟩
  · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨_, ⟨y, hy, rfl⟩, blockOf_shift hg a y⟩

theorem plane_placeDist (x y : Lattice) :
    Periods.plane.placeDist x y = placeDist x y := by
  have : Nonempty {z : Lattice // Periods.plane.proj z = 0} := ⟨⟨0, rfl⟩⟩
  have he (z : {z : Lattice // Periods.plane.proj z = 0}) : (z : Lattice) = 0 := z.property
  unfold Periods.placeDist placeDist
  simp [he]

theorem near_shift (g : StepGrid) (a : Lattice) (m : Finset (Mark Lattice Lattice))
    (r : ℝ) (x : Lattice) :
    IsNear g Periods.plane Periods.plane (m.image (markEquiv g a)) r
      (x + 2 • (g.mat *ᵥ a)) ↔ IsNear g Periods.plane Periods.plane m r x := by
  have hp (k : Mark Lattice Lattice) :
      markPlace g Periods.plane Periods.plane (markEquiv g a k) =
        markPlace g Periods.plane Periods.plane k + 2 • (g.mat *ᵥ a) := by
    rcases k with k | k | k
    · exact edgePlace_shift k _
    · exact blockPlace_shift g k a
    · exact coarsePlace_shift g k a
  unfold IsNear
  constructor
  · rintro ⟨k, hk, hd⟩
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hk
    exact ⟨l, hl, by simpa only [hp, plane_placeDist, planePlaceDist_shift] using hd⟩
  · rintro ⟨k, hk, hd⟩
    exact ⟨_, Finset.mem_image_of_mem _ hk,
      by simpa only [hp, plane_placeDist, planePlaceDist_shift] using hd⟩

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {D : StepData}
  {F : TermFamily 𝕜 n Lattice} {K : WeightFamily 𝕜 n Lattice}

local notation "X" => PlaneStep D F K

theorem fixed_shift (a : Lattice) (B : Finset Lattice) (m : Finset (Mark Lattice Lattice)) :
    (X).fixed (B.image (siteShift a)) (m.image (markEquiv D.g a)) =
      ((X).fixed B m).image (siteShift (D.g.mat *ᵥ a)) := by
  classical
  unfold StepOn.fixed
  rw [StepOn.sites, sitesOf_shift]
  apply image_filter_equiv (Equiv.addRight (D.g.mat *ᵥ a))
  intro x
  change IsNear D.g Periods.plane Periods.plane (m.image (markEquiv D.g a)) _
    (2 • (x + D.g.mat *ᵥ a)) ↔ IsNear D.g Periods.plane Periods.plane m _ (2 • x)
  rw [smul_add, near_shift]

theorem free_shift (a : Lattice) (B : Finset Lattice) (m : Finset (Mark Lattice Lattice)) :
    (X).free (B.image (siteShift a)) (m.image (markEquiv D.g a)) =
      ((X).free B m).image (siteShift (D.g.mat *ᵥ a)) := by
  classical
  unfold StepOn.free
  rw [StepOn.sites, sitesOf_shift]
  apply image_filter_equiv (Equiv.addRight (D.g.mat *ᵥ a))
  intro x
  change (¬ IsNear D.g Periods.plane Periods.plane (m.image (markEquiv D.g a)) _
    (2 • (x + D.g.mat *ᵥ a))) ↔ ¬ IsNear D.g Periods.plane Periods.plane m _ (2 • x)
  rw [smul_add, near_shift]



theorem mem_siteShift_image (a : Lattice) (P : Finset Lattice) (x : Lattice) :
    x + a ∈ P.image (siteShift a) ↔ x ∈ P := by
  simp only [Finset.mem_image, siteShift, add_right_cancel_iff, exists_eq_right]

theorem mem_edgeShift_image (a : Lattice) (P : Finset (EdgeOf Lattice)) (e : EdgeOf Lattice) :
    edgeShift a e ∈ P.image (edgeShift a) ↔ e ∈ P := by
  simp only [Finset.mem_image, (edgeShift_injective a).eq_iff, exists_eq_right]

theorem siteShift_image_map (a : Lattice) (P : Finset Lattice) :
    P.image (siteShift a) = P.map (Equiv.addRight a).toEmbedding := by
  ext x
  simp only [Finset.mem_image, Finset.mem_map]
  rfl

theorem bondsIn_shift (a : Lattice) (P : Finset Lattice) :
    Periods.plane.bondsIn (P.image (siteShift a)) =
      (Periods.plane.bondsIn P).image (edgeShift a) := by
  ext e
  obtain ⟨f, rfl⟩ := (edgeEquiv a).surjective e
  change edgeShift a f ∈ _ ↔ edgeShift a f ∈ _
  rw [mem_edgeShift_image]
  simp only [Periods.bondsIn, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
    tip_shift, edgeShift, mem_siteShift_image]

theorem edges_shift (a : Lattice) (B : Finset Lattice) :
    (X).edges (B.image (siteShift a)) =
      ((X).edges B).image (edgeShift (D.g.mat *ᵥ a)) := by
  unfold StepOn.edges StepOn.sites
  rw [sitesOf_shift]
  exact bondsIn_shift (D.g.mat *ᵥ a) (sitesOf D.g Periods.plane Periods.plane B)

theorem plaquettes_shift (a : Lattice) (B : Finset Lattice) :
    Periods.plane.plaquettesIn (B.image (siteShift a)) =
      (Periods.plane.plaquettesIn B).image (siteShift a) := by
  classical
  ext z
  obtain ⟨y, rfl⟩ := (Equiv.addRight a).surjective z
  change y + a ∈ Periods.plane.plaquettesIn (B.image (siteShift a)) ↔
    y + a ∈ (Periods.plane.plaquettesIn B).image (siteShift a)
  have hm (x : Lattice) : x + a ∈ B.image (siteShift a) ↔ x ∈ B :=
    mem_image_equiv (Equiv.addRight a) _ _
  rw [show y + a ∈ (Periods.plane.plaquettesIn B).image (siteShift a) ↔
    y ∈ Periods.plane.plaquettesIn B from mem_image_equiv (Equiv.addRight a) _ _]
  simp only [Periods.plaquettesIn, Finset.mem_filter]
  rw [show y + a + Periods.plane.step 0 = y + Periods.plane.step 0 + a by abel,
    show y + a + Periods.plane.step 1 = y + Periods.plane.step 1 + a by abel,
    show y + Periods.plane.step 0 + a + Periods.plane.step 1 =
      y + Periods.plane.step 0 + Periods.plane.step 1 + a by abel]
  simp only [hm]

theorem rows_shift (a : Lattice) (B : Finset Lattice) (m : Finset (Mark Lattice Lattice)) :
    (X).rows (B.image (siteShift a)) (m.image (markEquiv D.g a)) =
      ((X).rows B m).image (affineEquiv D.g a) := by
  classical
  ext z
  obtain ⟨r, rfl⟩ := (affineEquiv D.g a).surjective z
  have hplace : rowPlace D.g Periods.plane Periods.plane
      (Sum.map Prod.snd id (affineEquiv D.g a r)) =
      rowPlace D.g Periods.plane Periods.plane (Sum.map Prod.snd id r) +
        2 • (D.g.mat *ᵥ a) := by
    cases r with
    | inl r => exact edgePlace_shift r.2 _
    | inr Y => exact blockPlace_shift D.g Y a
  rw [mem_image_equiv]
  unfold StepOn.rows
  simp only [Finset.mem_filter]
  change (_ ∧ ¬ IsNear D.g Periods.plane Periods.plane (m.image (markEquiv D.g a)) _
      (rowPlace D.g Periods.plane Periods.plane (Sum.map Prod.snd id (affineEquiv D.g a r)))) ↔
    (_ ∧ ¬ IsNear D.g Periods.plane Periods.plane m _
      (rowPlace D.g Periods.plane Periods.plane (Sum.map Prod.snd id r)))
  rw [hplace, near_shift D.g a m, edges_shift]
  apply and_congr _ Iff.rfl
  cases r with
  | inl r =>
    change Sum.inl (r.1, edgeShift (D.g.mat *ᵥ a) r.2) ∈
        (Finset.univ ×ˢ ((X).edges B).image (edgeShift (D.g.mat *ᵥ a))).disjSum
          (B.image (siteShift a)) ↔ _
    simp only [Finset.mem_disjSum, Sum.inl.injEq, reduceCtorEq, and_false,
      exists_false, or_false, exists_eq_right, Finset.mem_product, Finset.mem_univ,
      true_and]
    exact mem_image_equiv (edgeEquiv (D.g.mat *ᵥ a)) _ _
  | inr Y =>
    change Sum.inr (Y + a) ∈ _ ↔ _
    simp only [Finset.mem_disjSum, Sum.inr.injEq, reduceCtorEq, and_false,
      exists_false, false_or, exists_eq_right]
    exact mem_image_equiv (Equiv.addRight a) _ _

theorem drawn_shift (a : Lattice) (B : Finset Lattice) (m : Finset (Mark Lattice Lattice)) :
    (X).drawn (B.image (siteShift a)) (m.image (markEquiv D.g a)) =
      ((X).drawn B m).image (siteShift a) := by
  classical
  unfold StepOn.drawn
  apply image_filter_equiv (Equiv.addRight a)
  intro y
  change IsNear D.g Periods.plane Periods.plane (m.image (markEquiv D.g a)) _
    (D.g.blockPlace (y + a)) ↔ IsNear D.g Periods.plane Periods.plane m _ (D.g.blockPlace y)
  rw [blockPlace_shift, near_shift]

theorem pattern_shift (a : Lattice) (C : Finset (StepLabel Lattice Lattice)) :
    StepOn.patternOf (C.image (shiftLabel D.g a)) =
      (StepOn.patternOf C).image (markEquiv D.g a) := by
  classical
  simp only [StepOn.patternOf, Finset.biUnion_image, Finset.image_biUnion]
  ext k
  simp only [Finset.mem_biUnion]
  refine exists_congr fun l => and_congr_right fun _ => ?_
  cases l <;> simp [shiftLabel, StepLabel.map, StepLabel.marks, markEquiv, edgeEquiv] <;> rfl

/-- Translate a state by whole blocks, transporting both spin configurations. -/
@[expose] noncomputable def shiftState (g : StepGrid) (a : Lattice)
    (s : StepState n Lattice Lattice) : StepState n Lattice Lattice where
  B := s.B.image (siteShift a)
  m := s.m.image (markEquiv g a)
  V y := s.V (y - a)
  q x := s.q (x - g.mat *ᵥ a)

@[simp] theorem stateV_shift (a : Lattice) (s : StepState n Lattice Lattice) (Y : Lattice) :
    (shiftState D.g a s).V (Y + a) = s.V Y := by simp [shiftState]

@[simp] theorem stateq_shift (a : Lattice) (s : StepState n Lattice Lattice) (x : Lattice) :
    (shiftState D.g a s).q (x + D.g.mat *ᵥ a) = s.q x := by simp [shiftState]

theorem diff_shift {n : ℕ} (q : Config Lattice n) (a : Lattice) (e : EdgeOf Lattice) :
    Periods.plane.diff (fun x => q (x - a)) (edgeShift a e) =
      Periods.plane.diff q e := by
  simp [Periods.diff, tip_shift, edgeShift]

end SigmaModel.ExpTranslation
