module

public import SigmaModel.Statements.Hist.DataSymmetry
public import SigmaModel.Proofs.Hist.EndSymmetry.Action

/-!
# HistoryTerminalSymmetry: translations by terminal intervals (P2:L1864, L2993)

A translation by a multiple of the mesh keeps the terminal axis, hence the prescribed passes
of P2:L1463–1469. The reference energy is invariant by `ReferenceSymmetry`.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist SigmaModel.HistEndSymmetry

namespace SigmaModel

private theorem HistoryTerminalSymmetry.mem_axis {mesh R z : ℕ}
    (hR : mesh ∣ R) (hz : z < R) : z ∈ terminalAxis mesh R ↔ mesh ∣ z := by
  have hstart : ∀ y, terminalStart mesh R y = mesh * y := by
    intro y
    simp [terminalStart, Nat.mod_eq_zero_of_dvd hR]
  simp only [terminalAxis, Finset.mem_image, Finset.mem_range, hstart]
  constructor
  · rintro ⟨y, _, rfl⟩
    exact dvd_mul_right _ _
  · rintro ⟨y, rfl⟩
    refine ⟨y, ?_, rfl⟩
    exact (Nat.lt_div_iff_mul_lt' hR y).mpr hz

private theorem HistoryTerminalSymmetry.mem_axis_add {mesh R : ℕ} [NeZero R]
    (hR : mesh ∣ R) (y w : ZMod R) (hw : mesh ∣ w.val) :
    (y + w).val ∈ terminalAxis mesh R ↔ y.val ∈ terminalAxis mesh R := by
  rw [HistoryTerminalSymmetry.mem_axis hR (ZMod.val_lt _),
    HistoryTerminalSymmetry.mem_axis hR (ZMod.val_lt _), ZMod.val_add,
    Nat.dvd_mod_iff hR, Nat.dvd_add_left hw]

theorem HistoryTerminalSymmetry.proof : HistoryTerminalSymmetry.Stmt := by
  intro n _ t _ cut a₂ _ k D b B _ _ R _ _ hmesh U hU rules hfam hsym E budget cap v hv1 hv2 d
  let σ : Site R R ≃ Site R R := Equiv.addRight v
  have hσ : TorusSymmetry σ := Or.inl ⟨v, fun _ => rfl⟩
  let β : Bond R ≃ Bond R := σ.prodCongr (Equiv.refl (Fin 2))
  have hβ : Induces σ β := induces_translation (a := v) fun _ => rfl
  have hpatch : ∀ e : Bond R, ({(β e).1, (β e).tip} : Finset (Site R R)) =
      ({e.1, e.tip} : Finset (Site R R)).map σ.toEmbedding := pair_act hβ
  have hpass : ∀ (e : Bond R) (q : Config (Site R R) n),
      terminalPass t.mesh 8 a₂ cut (q ∘ σ.symm) (β e) = terminalPass t.mesh 8 a₂ cut q e := by
    intro e q
    have haxis : (if e.2 = 0 then (β e).1.2.val else (β e).1.1.val) ∈ terminalAxis t.mesh R ↔
        (if e.2 = 0 then e.1.2.val else e.1.1.val) ∈ terminalAxis t.mesh R := by
      split
      · exact HistoryTerminalSymmetry.mem_axis_add hmesh e.1.2 v.2 (Nat.dvd_of_mod_eq_zero hv2)
      · exact HistoryTerminalSymmetry.mem_axis_add hmesh e.1.1 v.1 (Nat.dvd_of_mod_eq_zero hv1)
    unfold terminalPass
    rw [chord_act hβ]
    exact congrArg (fun a => cut.f (t.mesh * chord q e / a)) (if_congr haxis rfl rfl)
  have h := fun e => hsym σ hσ e (β e) (hpatch e) (fun r => hpass e r.1)
  choose h1 h2 m hmp _ h3 using h
  have hborel : ∀ e, BorelSpace (rules e).Mark := fun e => (hfam.2.1 e).1.2.1
  let S : StepSymmetry d :=
    { block := σ
      fine := σ
      observation := Equiv.refl Empty
      label := β
      mark := fun e =>
        have := hborel e
        have := hborel (β e)
        (m e).toMeasurableEquiv }
  have hchart : ∀ q : Config (Site R R) n, q ∘ σ.symm ∈ chart t.τ ↔ q ∈ chart t.τ :=
    mem_chart_act hβ t.τ
  have hU' : ∀ q ∈ chart t.τ, U (q ∘ σ.symm) = U q := by
    intro q hq
    have hs : q ∘ σ.symm = fun x => q (x + -v) := by
      funext x
      simp [σ]
    rw [hs]
    exact hU.1 (-v) q hq
  refine ⟨S, ⟨fun _ => rfl, fun y => y.elim, fun e => ⟨h1 e, h2 e, hmp e⟩,
    fun r => (hchart r.1).symm, ?_, ?_, ?_, fun _ y => y.elim, ?_⟩, fun _ => rfl⟩
  · intro r
    change Ecut t.rate r.1 < t.T ↔ Ecut t.rate (r.1 ∘ σ.symm) < t.T
    rw [Ecut_act hσ]
  · intro r hr
    have hr' : r.1 ∈ chart t.τ := hr
    have hr'' : r.1 ∘ σ.symm ∈ chart t.τ := (hchart r.1).mpr hr'
    have key : spinEnergy t U (r.1 ∘ σ.symm) = spinEnergy t U r.1 := by
      unfold spinEnergy
      rw [hU' _ hr', V_act hσ]
    exact (ite_eq_left hr'').trans (key.trans (ite_eq_left hr').symm)
  · intro r x
    exact ⟨cutoff_act hσ t r.1 x, ball_act hσ x (t.rcut + 1)⟩
  · intro e r
    exact ⟨(h3 e r).1, fun mark => ⟨((h3 e r).2 mark).1, ((h3 e r).2 mark).2.1⟩⟩

end SigmaModel
