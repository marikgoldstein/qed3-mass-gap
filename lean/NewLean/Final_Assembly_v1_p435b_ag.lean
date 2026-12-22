import ShipBase.B2
import NewLean.Interface_All_p435b_ag
import NewLean.Interface_GaussDom_v3_p435b_ag

theorem interface_proved : HiggsIF.Interface :=
  interface_of_gaussianDomination HiggsIF.gaussianDomination_proved
