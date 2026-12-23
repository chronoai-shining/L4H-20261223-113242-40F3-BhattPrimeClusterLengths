import Target
import Examples
import Chunk0
import Chunk1
import Chunk2
import Chunk3
import Chunk4
import Chunk5
import Chunk6
import Chunk7
import Chunk8
import Chunk9
import Chunk10
import Chunk11
import Chunk12
import Chunk13
import Chunk14
import Chunk15
import Chunk16
import Chunk17
import Chunk18
import Chunk19
import Chunk20

private theorem all_clusters : ClusterAuditPath ⟨0, 0, none⟩ ⟨10000, 279479, some 279451⟩ := by
  apply ClusterAuditPath.cons clusterBlock0
  apply ClusterAuditPath.cons clusterBlock1
  apply ClusterAuditPath.cons clusterBlock2
  apply ClusterAuditPath.cons clusterBlock3
  apply ClusterAuditPath.cons clusterBlock4
  apply ClusterAuditPath.cons clusterBlock5
  apply ClusterAuditPath.cons clusterBlock6
  apply ClusterAuditPath.cons clusterBlock7
  apply ClusterAuditPath.cons clusterBlock8
  apply ClusterAuditPath.cons clusterBlock9
  apply ClusterAuditPath.cons clusterBlock10
  apply ClusterAuditPath.cons clusterBlock11
  apply ClusterAuditPath.cons clusterBlock12
  apply ClusterAuditPath.cons clusterBlock13
  apply ClusterAuditPath.cons clusterBlock14
  apply ClusterAuditPath.cons clusterBlock15
  apply ClusterAuditPath.cons clusterBlock16
  apply ClusterAuditPath.cons clusterBlock17
  apply ClusterAuditPath.cons clusterBlock18
  apply ClusterAuditPath.cons clusterBlock19
  apply ClusterAuditPath.cons clusterBlock20
  apply ClusterAuditPath.cons clusterBlock21
  apply ClusterAuditPath.cons clusterBlock22
  apply ClusterAuditPath.cons clusterBlock23
  apply ClusterAuditPath.cons clusterBlock24
  apply ClusterAuditPath.cons clusterBlock25
  apply ClusterAuditPath.cons clusterBlock26
  apply ClusterAuditPath.cons clusterBlock27
  apply ClusterAuditPath.cons clusterBlock28
  apply ClusterAuditPath.cons clusterBlock29
  apply ClusterAuditPath.cons clusterBlock30
  apply ClusterAuditPath.cons clusterBlock31
  apply ClusterAuditPath.cons clusterBlock32
  apply ClusterAuditPath.cons clusterBlock33
  apply ClusterAuditPath.cons clusterBlock34
  apply ClusterAuditPath.cons clusterBlock35
  apply ClusterAuditPath.cons clusterBlock36
  apply ClusterAuditPath.cons clusterBlock37
  apply ClusterAuditPath.cons clusterBlock38
  apply ClusterAuditPath.cons clusterBlock39
  apply ClusterAuditPath.cons clusterBlock40
  apply ClusterAuditPath.cons clusterBlock41
  apply ClusterAuditPath.cons clusterBlock42
  apply ClusterAuditPath.cons clusterBlock43
  apply ClusterAuditPath.cons clusterBlock44
  apply ClusterAuditPath.cons clusterBlock45
  apply ClusterAuditPath.cons clusterBlock46
  apply ClusterAuditPath.cons clusterBlock47
  apply ClusterAuditPath.cons clusterBlock48
  apply ClusterAuditPath.cons clusterBlock49
  apply ClusterAuditPath.cons clusterBlock50
  apply ClusterAuditPath.cons clusterBlock51
  apply ClusterAuditPath.cons clusterBlock52
  apply ClusterAuditPath.cons clusterBlock53
  apply ClusterAuditPath.cons clusterBlock54
  apply ClusterAuditPath.cons clusterBlock55
  apply ClusterAuditPath.cons clusterBlock56
  apply ClusterAuditPath.cons clusterBlock57
  apply ClusterAuditPath.cons clusterBlock58
  apply ClusterAuditPath.cons clusterBlock59
  apply ClusterAuditPath.cons clusterBlock60
  apply ClusterAuditPath.cons clusterBlock61
  apply ClusterAuditPath.cons clusterBlock62
  apply ClusterAuditPath.cons clusterBlock63
  apply ClusterAuditPath.cons clusterBlock64
  apply ClusterAuditPath.cons clusterBlock65
  apply ClusterAuditPath.cons clusterBlock66
  apply ClusterAuditPath.cons clusterBlock67
  apply ClusterAuditPath.cons clusterBlock68
  apply ClusterAuditPath.cons clusterBlock69
  apply ClusterAuditPath.cons clusterBlock70
  apply ClusterAuditPath.cons clusterBlock71
  apply ClusterAuditPath.cons clusterBlock72
  apply ClusterAuditPath.cons clusterBlock73
  apply ClusterAuditPath.cons clusterBlock74
  apply ClusterAuditPath.cons clusterBlock75
  apply ClusterAuditPath.cons clusterBlock76
  apply ClusterAuditPath.cons clusterBlock77
  apply ClusterAuditPath.cons clusterBlock78
  apply ClusterAuditPath.cons clusterBlock79
  apply ClusterAuditPath.cons clusterBlock80
  apply ClusterAuditPath.cons clusterBlock81
  apply ClusterAuditPath.cons clusterBlock82
  apply ClusterAuditPath.cons clusterBlock83
  apply ClusterAuditPath.cons clusterBlock84
  apply ClusterAuditPath.cons clusterBlock85
  apply ClusterAuditPath.cons clusterBlock86
  apply ClusterAuditPath.cons clusterBlock87
  apply ClusterAuditPath.cons clusterBlock88
  apply ClusterAuditPath.cons clusterBlock89
  apply ClusterAuditPath.cons clusterBlock90
  apply ClusterAuditPath.cons clusterBlock91
  apply ClusterAuditPath.cons clusterBlock92
  apply ClusterAuditPath.cons clusterBlock93
  apply ClusterAuditPath.cons clusterBlock94
  apply ClusterAuditPath.cons clusterBlock95
  apply ClusterAuditPath.cons clusterBlock96
  apply ClusterAuditPath.cons clusterBlock97
  apply ClusterAuditPath.cons clusterBlock98
  apply ClusterAuditPath.cons clusterBlock99
  apply ClusterAuditPath.cons clusterBlock100
  apply ClusterAuditPath.cons clusterBlock101
  exact ClusterAuditPath.nil

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨?_, bhatt_four_examples⟩
  intro k
  exact all_clusters.sound ClusterState.validStart k.val (Nat.zero_le _) k.isLt
