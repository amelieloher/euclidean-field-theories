module

public import YMFlow.M3.Proofs.Retained.Fac

/-!
# x.retained, stage A3: the vertices at listed slots

The factors of `Fac` with their points written out (`jp`, `fp`, `gp`: the points of a joint, a fine and a gauge label).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Retained

open YMFlow YMFlow.M3 YMFlow.M3.Retained YMFlow.Lib.Ward

variable {N : ℕ} {ε : ℝ} (K : Construction N ε) (X : Lie N) {ι : Type}

/-- The point of a joint field label. -/
def jp (i : ι → JLab N) : ι → Dir → ℝ := fun x => ps K.b (Lib.Graphs.sJ (i x))

/-- The point of a fine field label. -/
def fp (g : ι → FLab N) : ι → Dir → ℝ := jp K fun x => fl (g x)

/-- The point of a gauge label. -/
def gp (φ : ι → GLab N) : ι → Dir → ℝ := fun x => ps K.b (Lib.Graphs.sP (φ x))

/-- A factor attached at the slot `r₀`, the points given one by one. -/
theorem att_list {m : ℕ} {f : ι → Fin m → JSlot N} {g : ι → T3} {r₀ : Fin m}
    (h : Att (fun i => ps K.b (f i r₀)) (Set.range fun r i => ps K.b (f i r)) g) (P : Fin m → ι → Dir → ℝ)
    (hP : ∀ r, P r = fun i => ps K.b (f i r)) : Att (P r₀) (Set.range P) g := by
  have e : P = fun r i => ps K.b (f i r) := funext hP
  rw [e]; exact h

variable {c : ℝ} {Cj : ℕ → ℝ} (W : LocalAction N c Cj) (H : HaarChart N)

theorem att_phi3 (i j k : ι → JLab N) (r₀ : Fin 3) : Att ((![jp K i, jp K j, jp K k] : Fin 3 → ι → Dir → ℝ) r₀)
    (Set.range ![jp K i, jp K j, jp K k]) fun x => T3.mk (jointPhiVert K W X ![i x, j x, k x]) :=
  att_list K (att_phi K X W (fun x => ![i x, j x, k x]) r₀) _ (Fin.forall_fin_succ.2 ⟨rfl, Fin.forall_fin_two.2 ⟨rfl, rfl⟩⟩)

theorem att_phi4 (i j k l : ι → JLab N) (r₀ : Fin 4) : Att ((![jp K i, jp K j, jp K k, jp K l] : Fin 4 → ι → Dir → ℝ) r₀)
    (Set.range ![jp K i, jp K j, jp K k, jp K l]) fun x => T3.mk (jointPhiVert K W X ![i x, j x, k x, l x]) :=
  att_list K (att_phi K X W (fun x => ![i x, j x, k x, l x]) r₀) _
    (Fin.forall_fin_succ.2 ⟨rfl, Fin.forall_fin_succ.2 ⟨rfl, Fin.forall_fin_two.2 ⟨rfl, rfl⟩⟩⟩)

theorem att_W1 (i : ι → JLab N) : Att (jp K i) {jp K i} fun x => T3.mk (jointWVert K W H X ![i x]) :=
  (att_list K (att_W K X W H (fun x => ![i x]) 0) ![jp K i] (Fin.forall_fin_one.2 rfl)).mono
    (Set.singleton_subset_iff.2 ⟨0, rfl⟩)

theorem att_D1 (i : ι → JLab N) (k : ι → FLab N) (φ : ι → GLab N) (r₀ : Fin 3) :
    Att ((![fp K k, gp K φ, jp K i] : Fin 3 → ι → Dir → ℝ) r₀) (Set.range ![fp K k, gp K φ, jp K i])
      fun x => T3.mk (dF K X ![i x] (k x) (φ x)) :=
  att_list K (att_D K X (fun x => ![i x]) k φ r₀) _ (Fin.forall_fin_succ.2 ⟨rfl, Fin.forall_fin_two.2 ⟨rfl, rfl⟩⟩)

theorem att_D2 (i : ι → Fin 2 → JLab N) (k : ι → FLab N) (φ : ι → GLab N) (r₀ : Fin 4) :
    Att ((![fp K k, gp K φ, jp K fun x => i x 0, jp K fun x => i x 1] : Fin 4 → ι → Dir → ℝ) r₀)
      (Set.range ![fp K k, gp K φ, jp K fun x => i x 0, jp K fun x => i x 1]) fun x => T3.mk (dF K X (i x) (k x) (φ x)) :=
  att_list K (att_D K X i k φ r₀) _
    (Fin.forall_fin_succ.2 ⟨rfl, Fin.forall_fin_succ.2 ⟨rfl, Fin.forall_fin_two.2 ⟨rfl, rfl⟩⟩⟩)

/-! ## The lines -/

/-- The decay of the three lines (a part of `ValidGap` and of x.joint (7)). -/
structure Dec3 (J : JointData N) : Prop where
  xi : (XiC (J.Itil K X)).ExpDecay X (jointLinkSites K.b) linkSites
  go : J.Go.ExpDecay X (fineLinkSites K.b) (fineLinkSites K.b)
  so : J.So.ExpDecay X (finePtSites K.b) (finePtSites K.b)

variable {K X} {J : JointData N} (h : Dec3 K X J)

include h

/-- The column of `Ξ_c` at a coarse label. -/
theorem att_xi (i : ι → JLab N) (e : FLab N) : Att (jp K i) {jp K i} fun x => T3.mk (xi K X J (i x) e) :=
  ((line_xi K X J h.xi).att i fun _ => e).mono (Set.singleton_subset_iff.2 (.inl rfl))

theorem att_G (g g' : ι → FLab N) : Att (fp K g) {fp K g, fp K g'} fun x => T3.mk (gG J (g x) (g' x)) :=
  (line_gG K X J h.go).att g g'

theorem att_G' (g g' : ι → FLab N) : Att (fp K g') {fp K g', fp K g} fun x => T3.mk (gG J (g x) (g' x)) :=
  (line_gG K X J h.go).att' g g'

theorem att_N (W : LocalAction N c Cj) (φ : ι → GLab N) (k : ι → FLab N) : Att (gp K φ) {gp K φ, fp K k}
    fun x => T3.mk (gN K X J (φ x) (k x)) := (line_gN K X J W h.so).att φ k

theorem att_N' (W : LocalAction N c Cj) (φ : ι → GLab N) (k : ι → FLab N) : Att (fp K k) {fp K k, gp K φ}
    fun x => T3.mk (gN K X J (φ x) (k x)) := (line_gN K X J W h.so).att' φ k

/-- The first factor: the column of `Ξ_c` at a coarse label. -/
theorem anch_xi (e : FLab N) (i : ι → JLab N) : Anch (midpt e.1) ({fun _ => midpt e.1} ∪ {fun _ => midpt e.1, jp K i})
    fun x => 1 * T3.mk (xi K X J (i x) e) :=
  (Anch.one (midpt e.1)).mul rfl ((line_xi K X J h.xi).att' i fun _ => e) (.inl rfl)

end YMFlow.M3.Proofs.Retained
